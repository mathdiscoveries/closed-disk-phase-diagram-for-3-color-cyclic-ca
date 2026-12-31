/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.RunSigns

/-! # A finite family of test intervals for the sampling times -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

variable {n : ℕ}

/-- Initial segment of a ring in the linear order starting at zero. -/
def prefixSites (n j : ℕ) := Finset.univ.filter (fun i : Fin n => i.val < j)

theorem prefix_card {j : ℕ} (hj : j ≤ n) : (prefixSites n j).card = j := by
  rcases hj.eq_or_lt with h|h
  · subst j
    simp [prefixSites]
  rw [show prefixSites n j = Finset.Iio (⟨j,h⟩ : Fin n) by
    ext; simp [prefixSites,Fin.lt_def],Fin.card_Iio]

theorem prefix_mono {j k : ℕ} (h : j ≤ k) : prefixSites n j ⊆ prefixSites n k :=
  fun _ h' => Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_lt_of_le (Finset.mem_filter.mp h').2 h⟩

theorem prefix_net (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ T : Finset ℕ, T.card ≤ 2*(⌊1/ε⌋₊+1) ∧ (∀ j ∈ T, j ≤ n) ∧
      ∀ j ≤ n, ∃ a ∈ T, ∃ b ∈ T, a ≤ j ∧ j ≤ b ∧ (b:ℝ)/n - (a:ℝ)/n ≤ ε := by
  let f := fun j : ℕ => ⌊((j:ℝ)/n)/ε⌋₊
  let S := fun k => (Finset.range (n+1)).filter (fun j => f j = k)
  let T := fun k => if h : (S k).Nonempty then
    ({(S k).min' h, (S k).max' h} : Finset ℕ) else ∅
  let R := Finset.range (⌊1/ε⌋₊+1)
  refine ⟨R.biUnion T,?_,?_,?_⟩
  · apply (Finset.card_biUnion_le).trans
    rw [mul_comm]
    refine le_trans (b := ∑ _k ∈ R, 2) ?_ (by simp [R])
    apply Finset.sum_le_sum
    intro k _
    unfold T
    split
    · exact (Finset.card_insert_le _ _).trans (by simp)
    simp
  · intro j hj
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hj
    have hsub : T k ⊆ S k := by
      unfold T
      split
      · exact Finset.insert_subset (Finset.min'_mem _ _)
          (Finset.singleton_subset_iff.mpr (Finset.max'_mem _ _))
      exact Finset.empty_subset _
    exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (hsub hk)).1)
  intro j hj
  have hr : f j ∈ R := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ he.le
    rcases eq_or_ne n 0 with rfl|hn
    · simp
    exact (div_le_one (by positivity : (0:ℝ) < n)).mpr (Nat.cast_le.mpr hj)
  have hm : j ∈ S (f j) := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),rfl⟩
  have hne : (S (f j)).Nonempty := ⟨j,hm⟩
  refine ⟨_,Finset.mem_biUnion.mpr ⟨f j,hr,?_⟩,_,Finset.mem_biUnion.mpr ⟨f j,hr,?_⟩,
    (S _).min'_le j hm,(S _).le_max' j hm,?_⟩
  · simp [T,hne]
  · simp [T,hne]
  have ha := (Finset.mem_filter.mp ((S _).min'_mem hne)).2
  have hb := (Finset.mem_filter.mp ((S _).max'_mem hne)).2
  have hl := Nat.floor_le (by positivity : 0 ≤ (((S _).min' hne:ℝ)/n)/ε)
  have hu := Nat.lt_floor_add_one ((((S _).max' hne:ℝ)/n)/ε)
  unfold f at ha hb
  rw [ha,le_div_iff₀ he] at hl
  rw [hb,div_lt_iff₀ he] at hu
  linarith

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
