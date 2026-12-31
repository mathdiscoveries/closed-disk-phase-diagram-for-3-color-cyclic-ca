/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Spacing
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ArcAdd

/-! # Long gaps after cutting at a selected point -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

variable {k : Counts} {f : Mark k → ℝ} {x : ℝ}

theorem pivot_gaps (A : Finset (Mark k)) (p : Mark k) (hp : p ∈ A)
    (hf : ∀ i, f i ∈ Set.Ico (0:ℝ) 1) (hi : Function.Injective f) (hx : x < 1) :
    (∀ i ∈ A, ∀ j, x < arc k f i j) ↔
    (fun i : {i // i ≠ p} => arc k f p i.val) ∈
      spacingRegion (Finset.univ.filter (fun i : {i // i ≠ p} => i.val ∈ A)) x := by
  have hpp : arc k f p p = 1 := by simp [arc]
  have hlt := (arc_order k f hf hi p).2
  have h (i j) (hij : arc k f p i < arc k f p j) :
      arc k f p i + arc k f i j = arc k f p j := by
    rcases arc_split hf p i j with he|he
    · exact he
    linarith [(arc_bounds hf i j).2]
  constructor
  · intro ha
    refine ⟨(arc_order k f hf hi p).1.comp Subtype.val_injective,
      fun i => ⟨ha p hp _, hlt i i.property⟩, ?_⟩
    intro i hmem
    have hs := ha i (Finset.mem_filter.mp hmem).2
    have he := h i p ((hlt i i.property).trans_eq hpp.symm)
    constructor
    · change arc k f p i.val + x < 1
      linarith [hs p]
    intro j hij
    exact (add_lt_add_right (hs j) _).trans_eq (h i j hij)
  rintro ⟨_,hb,hc⟩ i hai j
  by_cases hip : i = p
  · subst i
    by_cases hjp : j = p
    · rwa [hjp,hpp]
    exact (hb ⟨j,hjp⟩).1
  obtain ⟨hi₁,hi₂⟩ := hc ⟨i,hip⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hai⟩)
  change arc k f p i + x < 1 at hi₁
  rcases arc_split hf p i j with he|he
  · by_cases hjp : j = p
    · rw [hjp,hpp] at he
      rw [hjp]
      linarith
    have hj : arc k f p i < arc k f p j := by linarith [(arc_bounds hf i j).1]
    have hq : arc k f p i + x < arc k f p j := hi₂ ⟨j,hjp⟩ hj
    linarith
  linarith [(arc_bounds hf p j).1]

theorem remaining_starts {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset ι) (p : ι) (hp : p ∈ A) :
    (Finset.univ.filter (fun i : {i // i ≠ p} => i.val ∈ A)).card + 1 = A.card := by
  classical
  let J := Finset.univ.filter (fun i : {i // i ≠ p} => i.val ∈ A)
  have he : J.image Subtype.val = A.erase p := by
    ext i
    simp [J,Finset.mem_erase]
    grind
  rw [← Finset.card_erase_add_one hp, ← he, Finset.card_image_of_injective _ Subtype.val_injective]

theorem only_spike (n : ℕ) (i : Mark (0,0,n)) : sign (0,0,n) i = 0 := by
  rcases i with i|i|i
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  simp [sign]

theorem max_gap {n : ℕ} {g : Mark (0,0,n) → ℝ} (hg : ∀ i, g i ∈ Set.Ico (0:ℝ) 1)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    (stepSpikeMax (0,0,n) g).val ≤ x ↔ ¬∃ i, ∀ j, x < arc (0,0,n) g i j := by
  rw [stop_le hg hx.1.le hx.2]
  simp [only_spike,balance]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
