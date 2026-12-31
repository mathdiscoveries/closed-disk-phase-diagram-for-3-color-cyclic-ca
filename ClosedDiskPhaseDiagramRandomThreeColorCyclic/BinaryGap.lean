/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Binary

/-! # Gap criterion for the two-level lift -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


open Fin.CommRing
variable {n : ℕ} [NeZero n] {x : Fin n → Fin 3} {a : Fin 3}

/-- Starting at any high site, the next high site is at most one maximal gap away. -/
theorem next_high (hx : ∀ i, x i = a ∨ x i = a+1)
    (u : Fin n) (hu : x u = a+1) :
    ∃ v, x v = a+1 ∧ forwardSteps u v ≤ sSup (recordGaps (height x)) := by
  have hr := binary_records hx ⟨u,hu⟩
  have hp := height_period x
  have hn : 0 < n := NeZero.pos n
  have hw := abs_nonneg (winding x)
  obtain ⟨l,r,hl,hr',_,hrr,hno,_,hg⟩ := around hn hw hp (u.val : ℤ)
  have he : l = (u.val : ℤ) := by
    exact hl.eq_of_not_lt fun h => hno _ ⟨h,hr'⟩ ((hr _).mpr (by simpa using hu))
  subst l
  have hb := gap_bound hn hp _ hg
  refine ⟨(r : Fin n),(hr r).mp hrr,?_⟩
  rw [forward_unique _ _ (r-u.val).toNat (by omega) hb]
  · exact (gap_max hn hw hp).1.2 hg
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  simp

/-- Pick the left endpoint of a maximal record gap. -/
theorem far_high (hx : ∀ i, x i = a ∨ x i = a+1)
    (hh : ∃ i, x i = a+1) :
    ∃ u, x u = a+1 ∧ ∀ v, x v = a+1 →
      sSup (recordGaps (height x)) ≤ forwardSteps u v := by
  obtain ⟨_,l,hl,_,hno⟩ := (gap_max (NeZero.pos n) (abs_nonneg _) (height_period x)).1.1
  refine ⟨(l : Fin n),(binary_records hx hh l).mp hl,?_⟩
  intro v hv
  obtain ⟨hp,_,he⟩ := forward_bounds (l : Fin n) v
  by_contra! hs
  apply hno (l + (forwardSteps (l : Fin n) v : ℤ)) ⟨by omega,by omega⟩
  rw [binary_records hx hh,Int.cast_add,Int.cast_natCast,he,hv]

theorem gap_scale (hn : 3 ≤ n) (x : Fin n → Fin 3) :
    (scaled x).val ≤ (↑(sSup (recordGaps (height x))) : ℝ) / n ∧
    (↑(sSup (recordGaps (height x))) : ℝ) / n ≤ (scaled x).val + 1/n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ht,_,_,he⟩ := deterministic_transient n hn x
  rw [he,← add_div]
  have hn' : 0 < (n:ℝ) := by positivity
  constructor <;> apply div_le_div_of_nonneg_right _ hn'.le <;> norm_cast <;> omega

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
