/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.MarkSum
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ArcAdd

/-! # Balance zero is equality of two plateau heights -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n] {x : Fin n → Fin 3} {k : Counts}
  {v : Mark k → Fin n} {g : Mark k → ℝ}

theorem integer_arc {a b : ℤ} (ha : a < b) (hb : b ≤ a+n) :
    (forwardSteps (a : Fin n) (b : Fin n) : ℤ) = b-a := by
  rw [forward_unique _ _ (b-a).toNat (by omega) (by omega)]
  · omega
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  simp

theorem mark_balance (hv : Function.Injective v)
    (he : ∀ j, marked (oriented x) j ↔ ∃ l, v l = j)
    (hj : ∀ l, jump (oriented x) (v l) = sign k l)
    (ho : ∀ i l j, forwardSteps (v i) (v l) < forwardSteps (v i) (v j) ↔
      arc k g i l < arc k g i j) (i j : Mark k) {a b : ℤ}
    (ha : (a : Fin n) = v i) (hb : (b : Fin n) = v j) (hl : a < b) (hu : b ≤ a+n) :
    balance k g i j = 0 ↔ baseHeight x b = baseHeight x (a+1) := by
  have hd := integer_arc hl hu
  rw [ha,hb] at hd
  have hm := mark_sum hv he hj i ha (b-a-1).toNat (by omega)
  have ht (l : Mark k) : forwardSteps (v i) (v l) ≤ (b-a-1).toNat ↔ arc k g i l < arc k g i j :=
    Iff.trans (by omega) (ho i l j)
  simp_rw [ht,show a+((b-a-1).toNat:ℤ)+1 = b by omega] at hm
  unfold balance
  omega

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
