/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BlockMass
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SampleScale

/-! # Intervals between consecutive occurrences of the base color -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


open Fin.CommRing
variable {n : ℕ} [NeZero n] {x : Fin n → Fin 3} {i j : Fin n} {d e : ℕ}

/-- A complete interval ending at zero, measured in edges. -/
def runEnd (x : Fin n → Fin 3) (i : Fin n) (d : ℕ) : Prop :=
  x i = 0 ∧ 0 < d ∧ x (i-d) = 0 ∧ ∀ k : ℕ, 0 < k → k < d → x (i-k) ≠ 0

theorem run_exists (hi : x i = 0) : ∃ d, runEnd x i d := by
  have hx : ∃ d : ℕ, 0 < d ∧ x (i-d) = 0 :=
    ⟨n,NeZero.pos n,by simp [hi]⟩
  obtain ⟨hd,he⟩ := Nat.find_spec hx
  exact ⟨_,hi,hd,he,fun k hk hk' h => Nat.find_min hx hk' ⟨hk,h⟩⟩

theorem run_unique (hi : runEnd x i d) (hj : runEnd x i e) : d = e := by
  rcases lt_trichotomy d e with h|h|h
  · exact (hj.2.2.2 _ hi.2.1 h hi.2.2.1).elim
  · exact h
  exact (hi.2.2.2 _ hj.2.1 h hj.2.2.1).elim

theorem run_separate (hi : runEnd x i d) (hj : runEnd x j e) (hne : i ≠ j)
    {k l : ℕ} (hk : 0 < k) (hkd : k < d) (hl : 0 < l) (hle : l < e) :
    i-k ≠ j-l := by
  intro he
  rcases lt_trichotomy k l with h|rfl|h
  · have hr : j - (↑(l-k):Fin n) = i := by
      rw [Nat.cast_sub h.le,show j-((l:Fin n)-k) = j-l+k by abel,← he,sub_add_cancel]
    exact hj.2.2.2 _ (by omega : 0 < l-k) (by omega) (by rw [hr,hi.1])
  · exact hne (sub_left_inj.mp he)
  have hr : i - (↑(k-l):Fin n) = j := by
    rw [Nat.cast_sub h.le,show i-((k:Fin n)-l) = i-k+l by abel,he,sub_add_cancel]
  exact hi.2.2.2 _ (by omega : 0 < k-l) (by omega) (by rw [hr,hj.1])

/-- Reorder the interior of one interval. The permutation is chosen only
from the positions of the zeros. -/
def runSwap (x : Fin n → Fin 3) (i : Fin n) (k l : ℕ) : Fin n → Fin 3 :=
  if ∃ d, runEnd x i d ∧ 0 < k ∧ k < d ∧ 0 < l ∧ l < d then
    x ∘ Equiv.swap (i-k) (i-l) else x

theorem swap_zeros (i : Fin n) (k l : ℕ) (j : Fin n) :
    runSwap x i k l j = 0 ↔ x j = 0 := by
  unfold runSwap
  split
  · rename_i h
    obtain ⟨d,hi,hk,hkd,hl,hld⟩ := h
    have ha := hi.2.2.2 k hk hkd
    have hb := hi.2.2.2 l hl hld
    by_cases hj : j = i-k
    · simp [hj,ha,hb]
    by_cases hj' : j = i-l
    · simp [hj',ha,hb]
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hj hj']
  rfl

theorem swap_run (i : Fin n) (k l : ℕ) :
    runEnd (runSwap x i k l) j d ↔ runEnd x j d := by
  simp only [runEnd,swap_zeros,ne_eq]

theorem swap_away (hj : runEnd x j e) (hne : i ≠ j)
    (k l r : ℕ) (hr : 0 < r) (hre : r < e) :
    runSwap x i k l (j-r) = x (j-r) := by
  unfold runSwap
  split
  · rename_i h
    obtain ⟨d,hi,hk,hkd,hl,hld⟩ := h
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne
      (run_separate hi hj hne hk hkd hr hre).symm
      (run_separate hi hj hne hl hld hr hre).symm]
  rfl

theorem swap_twice (i : Fin n) (k l : ℕ) :
    Function.Involutive (fun x => runSwap x i k l) := by
  intro x
  change runSwap (runSwap x i k l) i k l = x
  rw [runSwap]
  simp only [swap_run]
  unfold runSwap
  split <;> simp [Function.comp_def]

theorem swap_mass (p : ColorProbTriple) (i : Fin n) (k l : ℕ) (A : Set (Fin n → Fin 3)) :
    (iidColors n p).toMeasure.real {x | runSwap x i k l ∈ A} =
      (iidColors n p).toMeasure.real A := by
  let μ := (iidColors n p).toMeasure
  let F := fun x => runSwap x i k l
  have he : μ.map F = μ := by
    apply Measure.ext_of_singleton
    intro x
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
    have hs : F ⁻¹' {x} = {F x} := by
      ext y
      exact (swap_twice i k l).eq_iff
    rw [hs]
    unfold F runSwap
    split
    · change Measure.pi _ _ = Measure.pi _ _
      rw [Measure.pi_singleton,Measure.pi_singleton]
      apply Equiv.prod_comp (Equiv.swap (i-k) (i-l)) (fun j => (PMF.ofFintype (fun a => ENNReal.ofReal (p.val a)) (color_sum p)).toMeasure {x j})
    rfl
  have hm := congrArg (fun ν : Measure (Fin n → Fin 3) => ν A) he
  rw [Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet] at hm
  exact congrArg ENNReal.toReal hm

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
