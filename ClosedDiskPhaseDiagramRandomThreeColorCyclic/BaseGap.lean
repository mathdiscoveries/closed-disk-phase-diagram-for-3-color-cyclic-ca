/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BaseReturn

/-! # Upper bound on record gaps from stopping distances -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n] {x : Fin n → Fin 3} {L D : ℕ}

theorem base_gap (hd : ∀ a : ℤ, ∃ j : ℤ, a < j ∧ j ≤ a+L ∧ oriented x j = 1)
    (hsep : ∀ i j : ℤ, marked (oriented x) i → i < j → j ≤ i+L →
      ¬ marked (oriented x) j)
    (hs : ∀ i : ℤ, marked (oriented x) i → jump (oriented x) i ≠ 1 →
      ∃ j : ℤ, i < j ∧ j ≤ i+D ∧ baseHeight x j = baseHeight x (i+1) ∧
        (jump (oriented x) j = 1 ∨ jump (oriented x) i = 0 ∧ jump (oriented x) j = 0 ∧
          marked (oriented x) j)) :
    sSup (recordGaps (height x)) ≤ D + 2*L + 1 := by
  have hp := height_period x
  obtain ⟨_,a,ha,_,hn⟩ := (gap_max (NeZero.pos n) (abs_nonneg _) hp).1.1
  have hstop (i : ℤ) (hi : jump (oriented x) i = -1) :
      ∃ j : ℤ, i < j ∧ j ≤ i+D ∧ baseHeight x j = baseHeight x (i+1) ∧
        jump (oriented x) j = 1 := by
    obtain ⟨j,hj,hj',hb,he⟩ := hs i ((offset_bounds (oriented x) i).2.2.2.2.1
      (by omega)) (by omega)
    exact ⟨j,hj,hj',hb,he.resolve_right (fun h => by omega)⟩
  have high (j : ℤ) (hj : a < j) (hj' : j ≤ a+1+2*L+D)
      (hh : height x a ≤ height x j) : sSup (recordGaps (height x)) ≤ D + 2*L + 1 := by
    by_contra! h
    exact hh.not_gt (gap_strict ha hn j hj (by omega))
  obtain ⟨_,ho,_,he,_,_,_,hj⟩ := offset_bounds (oriented x) a
  have h : height x a = baseHeight x a + offset (oriented x) a := by simp [baseHeight]
  by_cases h2 : offset (oriented x) a = 2
  · obtain ⟨hm,hv⟩ := he.mp h2
    have hb := base_step x a
    by_cases h1 : jump (oriented x) a = 1
    · obtain ⟨v,hl,hu,hh⟩ := one_high hd hsep hstop a (a+1) (by omega) (by omega)
      exact high v hl hu hh
    obtain ⟨j,hl,hu,hj',hsj⟩ := hs a hm h1
    have he' := (offset_bounds (oriented x) j).2.2.2.1
    have hjm : offset (oriented x) j = 2 := by
      rcases hsj with hj|⟨_,hj,hm⟩
      · exact he'.mpr ⟨(offset_bounds (oriented x) j).2.2.2.2.1 (by omega),by omega⟩
      exact he'.mpr ⟨hm,hj.ge⟩
    have hjh : height x j = baseHeight x j + offset (oriented x) j := by simp [baseHeight]
    exact high j hl (by omega) (by omega)
  obtain ⟨v,hl,hu,hh⟩ := one_high hd hsep hstop a a le_rfl (by omega)
  exact high v hl (by omega) hh

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
