/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Spacing

/-! # Reopening the selected gaps and preserving rank -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

variable {ι : Type} {f g : ι → ℝ} {x : ℝ} {J : Finset ι}

theorem ranks_preserved (hf : Function.Injective f)
    (h : ∀ i j, f i < f j → g i < g j) :
    Function.Injective g ∧ beforeCount J g = beforeCount J f := by
  have hr (i j) : g i < g j ↔ f i < f j := by
    refine ⟨fun hij => ?_,h i j⟩
    rcases lt_trichotomy (f i) (f j) with ht|he|ht
    · exact ht
    · exact (hij.ne (congrArg g (hf he))).elim
    · exact (not_lt_of_ge (h _ _ ht).le hij).elim
  constructor
  · intro i j he
    exact hf (le_antisymm (le_of_not_gt fun hu => ((hr _ _).mpr hu).ne he.symm)
      (le_of_not_gt fun hu => ((hr _ _).mpr hu).ne he))
  · funext i
    simp only [beforeCount, hr]

theorem reopen (hx : 0 ≤ x) (hf : Function.Injective f)
    (h : ∀ i, f i ∈ Set.Ioo 0 (1 - ((J.card:ℝ)+1)*x)) :
    let g := fun i => ((beforeCount J f i:ℝ)+1)*x + f i
    g ∈ spacingRegion J x ∧ beforeCount J g = beforeCount J f := by
  intro g
  have ho (i j) (hij : f i < f j) : g i < g j := by
    have hc : (beforeCount J f i:ℝ) ≤ beforeCount J f j := by
      exact_mod_cast before_mono hij
    unfold g
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hx) hij
  have hh := ranks_preserved (J := J) hf ho
  have hb (i) : g i < 1 := by
    have hc : (beforeCount J f i:ℝ) ≤ J.card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset (fun j => f j < f i) J)
    unfold g
    nlinarith [(h i).2]
  refine ⟨⟨hh.1,fun i => ⟨?_,hb i⟩,fun i hi => ⟨?_,?_⟩⟩,hh.2⟩
  · unfold g
    nlinarith [(h i).1, Nat.cast_nonneg (α := ℝ) (beforeCount J f i)]
  · have hc : beforeCount J f i < J.card := by
      apply Finset.card_lt_card
      exact ⟨Finset.filter_subset _ _,fun hu =>
        lt_irrefl _ (Finset.mem_filter.mp (hu hi)).2⟩
    have ht : (beforeCount J f i:ℝ)+1 ≤ J.card := by exact_mod_cast hc
    unfold g
    nlinarith [(h i).2]
  · intro j hij
    have hu : f i < f j := by
      rcases lt_trichotomy (f i) (f j) with h'|he|h'
      · exact h'
      · exact (hij.ne (congrArg g (hf he))).elim
      · exact (not_lt_of_ge (ho _ _ h').le hij).elim
    have ht : (beforeCount J f i:ℝ)+1 ≤ beforeCount J f j := by
      exact_mod_cast before_strict hi hu
    unfold g
    nlinarith

theorem rank_piece (J : Finset ι) {x : ℝ} (hx : 0 ≤ x) (r : ι → ℕ) :
    {f | f ∈ spacingRegion J x ∧ beforeCount J f = r} =
      (fun f : ι → ℝ => (fun i => -(((r i:ℝ)+1)*x)) + f) ⁻¹'
        {f | (Function.Injective f ∧ (∀ i, f i ∈ Set.Ioo 0 (1 - ((J.card:ℝ)+1)*x))) ∧
          beforeCount J f = r} := by
  ext f
  let g := (fun i => -(((r i:ℝ)+1)*x)) + f
  constructor
  · rintro ⟨hf,hr⟩
    have he (i) : g i = f i - ((beforeCount J f i:ℝ)+1)*x := by
      simp [g,hr,sub_eq_neg_add]
    have hh := ranks_preserved (J := J) hf.1
      (g := g) (fun i j hij => by rw [he,he]; exact close_order hf hij)
    exact ⟨⟨hh.1, fun i => by change g i ∈ _; rw [he]; exact close_gaps hf i⟩,hh.2.trans hr⟩
  · rintro ⟨⟨hg,hm⟩,hr⟩
    have ht := reopen (f := g) (J := J) hx hg hm
    have he : (fun i => ((beforeCount J g i:ℝ)+1)*x + g i) = f := by
      funext i
      change beforeCount J g = r at hr
      rw [hr]
      simp [g]
    dsimp only at ht
    rw [he] at ht
    exact ⟨ht.1,ht.2.trans hr⟩

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
