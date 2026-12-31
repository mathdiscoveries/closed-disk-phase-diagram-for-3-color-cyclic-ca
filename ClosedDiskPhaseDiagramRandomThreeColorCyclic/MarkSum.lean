/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BaseCross
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Binary

/-! # Recover plateau heights from the directed sum of marked steps -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n] {x : Fin n → Fin 3} {k : Counts}
  {v : Mark k → Fin n}

theorem mark_sum (hv : Function.Injective v)
    (he : ∀ j, marked (oriented x) j ↔ ∃ l, v l = j)
    (hj : ∀ l, jump (oriented x) (v l) = sign k l)
    (i : Mark k) {b : ℤ} (hb : (b : Fin n) = v i) (d : ℕ) (hd : d ≤ n) :
    baseHeight x (b+d+1) = baseHeight x (b+1) +
      3 * ∑ l, if forwardSteps (v i) (v l) ≤ d then sign k l else 0 := by
  induction d with
  | zero =>
    have hn (l : Mark k) : ¬ forwardSteps (v i) (v l) ≤ 0 :=
      (forward_bounds (v i) (v l)).1.not_ge
    simp [hn]
  | succ d ih =>
    have ht : (↑(b+(d+1:ℕ)) : Fin n) = v i + ((d+1:ℕ):Fin n) := by
      rw [Int.cast_add,hb,Int.cast_natCast]
    have hj' : jump (oriented x) (v i + ((d+1:ℕ):Fin n)) =
        ∑ l, if forwardSteps (v i) (v l) = d+1 then sign k l else 0 := by
      have heq (l : Mark k) : forwardSteps (v i) (v l) = d+1 ↔
          v l = v i + ((d+1:ℕ):Fin n) := by
        constructor
        · intro h
          rw [← h,(forward_bounds _ _).2.2]
        intro h
        exact forward_unique _ _ _ (by omega) hd h.symm
      simp_rw [heq]
      by_cases h : marked (oriented x) (v i + ((d+1:ℕ):Fin n))
      · obtain ⟨l,hl⟩ := (he _).mp h
        rw [← hl,hj]
        simp [hv.eq_iff]
      have hzero := not_imp_comm.mp (offset_bounds (oriented x)
        (v i + ((d+1:ℕ):Fin n))).2.2.2.2.1 h
      have hne (l : Mark k) : v l ≠ v i + ((d+1:ℕ):Fin n) := fun hl =>
        h ((he _).mpr ⟨l,hl⟩)
      simp only [hne,hzero,ite_false,Finset.sum_const_zero]
    rw [base_step,ht,hj',show b + (↑(d+1:ℕ) : ℤ) = b+d+1 by omega,ih (by omega),
      add_assoc,← mul_add,← Finset.sum_add_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro l _
    split_ifs <;> omega

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
