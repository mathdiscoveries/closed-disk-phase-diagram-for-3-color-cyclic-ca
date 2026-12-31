/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.MarkOrder
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Cells
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ArcAdd

/-! # Comparing directed distances with and without replacing samples by cells -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n] {k : Counts}
  {u : Mark k → Fin n} {g : Mark k → ℝ}

theorem forward_neg (a b : Fin n) : forwardSteps (-a) (-b) = forwardSteps b a := by
  obtain ⟨h,h',he⟩ := forward_bounds b a
  apply forward_unique _ _ _ h h'
  calc
    -a + (forwardSteps b a : Fin n) =
        -(b + (forwardSteps b a : Fin n)) + (forwardSteps b a : Fin n) := by rw [he]
    _ = -b := by abel

theorem mesh_length {a b : Fin n} {y z : ℝ} (hy : y ∈ cell a) (hz : z ∈ cell b)
    (he : a = b → y = z) :
    |(forwardSteps a b : ℝ) / n - (if 0 < z-y then z-y else 1+(z-y))| ≤ 1/n := by
  obtain ⟨hi₁,hi₂⟩ := cell_bounds hy
  obtain ⟨hj₁,hj₂⟩ := cell_bounds hz
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have he' : 0 < z-y ↔ a.val < b.val := by
    rw [sub_pos]
    constructor
    · intro h
      rcases lt_trichotomy a.val b.val with hl|hl|hl
      · exact hl
      · exact (h.ne (he (Fin.ext hl))).elim
      exact (h.not_ge (cell_mono hz hy hl).le).elim
    exact cell_mono hy hz
  simp only [forwardSteps,he']
  split_ifs with h
  · rw [Nat.cast_sub h.le,abs_le]
    constructor <;> field_simp <;> linarith
  rw [Nat.cast_sub (by omega), Nat.cast_add,abs_le]
  constructor <;> field_simp <;> linarith

theorem mark_arc (hu : Function.Injective u) (hc : ∀ i, g i ∈ cell (u i)) (i j : Mark k) :
    |(forwardSteps (reading k u i) (reading k u j) : ℝ)/n - arc k g i j| ≤ 1/n := by
  by_cases h : k.1 < k.2.1
  · simp only [arc,reading,ite_eq_left h,forward_neg]
    exact mesh_length (hc j) (hc i) (fun he => congrArg _ (hu he))
  simp only [arc,reading,ite_eq_right h]
  exact mesh_length (hc i) (hc j) (fun he => congrArg _ (hu he))

theorem mark_arc_order (hg : ∀ i, g i ∈ Set.Ico (0:ℝ) 1)
    (hu : Function.Injective u) (hc : ∀ i, g i ∈ cell (u i))
    (hsep : ∀ i j, 2/(n:ℝ) < arc k g i j) (i l j : Mark k) :
    forwardSteps (reading k u i) (reading k u l) < forwardSteps (reading k u i) (reading k u j) ↔
      arc k g i l < arc k g i j := by
  have h (r s : Mark k) (hrs : arc k g i r < arc k g i s) :
      forwardSteps (reading k u i) (reading k u r) < forwardSteps (reading k u i) (reading k u s) := by
    have hv := arc_split hg i r s
    have h₁ := (arc_bounds hg r s).2
    have h₂ := hsep r s
    rw [show (2:ℝ)/n = 1/n+1/n by ring] at h₂
    rw [← Nat.cast_lt (α := ℝ),← div_lt_div_iff_of_pos_right (show 0 < (n:ℝ) by exact_mod_cast NeZero.pos n)]
    rcases hv with h'|h' <;> linarith [(abs_le.mp (mark_arc hu hc i r)).2,
      (abs_le.mp (mark_arc hu hc i s)).1]
  refine ⟨fun hl => ?_,h l j⟩
  rcases lt_trichotomy (arc k g i l) (arc k g i j) with ht|ht|ht
  · exact ht
  · have hi : Function.Injective g := by
      intro r s he
      by_contra hn
      rcases lt_or_gt_of_ne (show (u r).val ≠ (u s).val from fun hl => hn (hu (Fin.ext hl))) with h'|h'
      · exact (cell_mono (hc r) (hc s) h').ne he
      exact (cell_mono (hc s) (hc r) h').ne he.symm
    obtain rfl := (arc_order k g hg hi i).1 ht
    exact (lt_irrefl _ hl).elim
  exact (hl.not_ge (h j l ht).le).elim

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
