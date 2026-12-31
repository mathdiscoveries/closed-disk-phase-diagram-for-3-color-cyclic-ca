/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Definitions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

/-! # Integer lifts and reflection of the ring -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing

variable {n : ℕ} [NeZero n]

theorem site_cast (j : ℤ) : Fin.ofNat n (j % (n:ℤ)).toNat = (j : Fin n) := by
  rw [Fin.ofNat_eq_cast, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _
    (by exact_mod_cast NeZero.ne n)), Int.emod_def, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Fin.natCast_self]
  simp

theorem height_step (x : Fin n → Fin 3) (i : ℤ) :
    height x (i+1) - height x i = edge (oriented x) (i : Fin n) := by
  simp only [height, site_cast]
  by_cases hi : 0 ≤ i
  · have he : Finset.Ico 0 (i+1) = insert i (Finset.Ico 0 i) := by
      ext; simp; omega
    rw [he, Finset.sum_insert (by simp), Finset.Ico_eq_empty_of_le hi,
        Finset.Ico_eq_empty_of_le (show 0 ≤ i+1 by omega)]
    simp
  · have he : Finset.Ico i 0 = insert i (Finset.Ico (i+1) 0) := by
      ext; simp; omega
    rw [he, Finset.sum_insert (by simp), Finset.Ico_eq_empty_of_le (show i ≤ 0 by omega),
        Finset.Ico_eq_empty_of_le (show i+1 ≤ 0 by omega)]
    abel

theorem edge_cast (x : Fin n → Fin 3) (i : Fin n) :
    (edge x i : Fin 3) = x (i+1) - x i := by
  have h : ∀ a b : Fin 3, ((if b = a then 0 else if b = a+1 then 1 else -1 : ℤ) :
      Fin 3) = b - a := by decide
  exact h _ _

theorem winding_three (x : Fin n → Fin 3) : 3 ∣ winding x := by
  apply (CharP.intCast_eq_zero_iff (Fin 3) 3 _).mp
  simp only [winding, Int.cast_sum, edge_cast, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin n)) x)

theorem winding_orient (x : Fin n → Fin 3) : winding (oriented x) = |winding x| := by
  unfold oriented
  split_ifs with h
  · rw [abs_of_neg h]
    let e : Equiv.Perm (Fin n) := Function.Involutive.toPerm (fun i => -i-1)
      (by intro i; dsimp; abel)
    have hr : ∀ a b : Fin 3, (if b = a then 0 else if b = a+1 then 1 else -1 : ℤ) =
        -(if a = b then 0 else if a = b+1 then 1 else -1 : ℤ) := by decide
    unfold winding
    rw [← Equiv.sum_comp e (edge x), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have he : e i = -i-1 := rfl
    simp only [edge, he, neg_add_cancel_right, neg_add_rev, sub_eq_add_neg, add_comm (-1 : Fin n)]
    exact hr _ _
  · exact (abs_of_nonneg (le_of_not_gt h)).symm

theorem oriented_repeat (x : Fin n → Fin 3) (u v : ℕ) :
    step^[u] (oriented x) = step^[v] (oriented x) ↔ step^[u] x = step^[v] x := by
  let R := fun (y : Fin n → Fin 3) (i : Fin n) => y (-i)
  have comm : Function.Commute step R := by
    intro y; funext i
    simp only [step, R, neg_add_rev, sub_eq_add_neg, neg_neg, add_comm (1 : Fin n),
      add_comm (-1 : Fin n), or_comm]
  have inj : Function.Injective R := by
    intro y z he; funext i; simpa [R] using congrFun he (-i)
  unfold oriented
  split_ifs
  · rw [comm.iterate_left u x, comm.iterate_left v x, inj.eq_iff]
  · rfl

theorem all_int_of_step {P : ℤ → Prop} (hz : P 0) (hs : ∀ i, P (i+1) ↔ P i) (i : ℤ) :
    P i := by
  induction i using Int.induction_on with
  | zero => exact hz
  | succ i ih => exact (hs _).mpr ih
  | pred i ih => exact (hs _).mp (by simpa only [sub_add_cancel] using ih)

theorem height_cast (x : Fin n → Fin 3) (i : ℤ) :
    (height x i : Fin 3) = oriented x (i : Fin n) := by
  apply all_int_of_step (P := fun j => (height x j : Fin 3) = oriented x (j : Fin n)) _ _ i
  · simp [height]
  intro j
  rw [sub_eq_iff_eq_add.mp (height_step x j), Int.cast_add, edge_cast,
    Int.cast_add, Int.cast_one]
  constructor <;> intro he
  all_goals grind

theorem height_period (x : Fin n → Fin 3) (i : ℤ) :
    height x (i+n) = height x i + |winding x| := by
  apply all_int_of_step (P := fun j => height x (j+n) = height x j + |winding x|) _ _ i
  · have aux (k : ℕ) : height x k = height x 0 +
        ∑ j ∈ Finset.range k, edge (oriented x) (j : Fin n) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, sub_eq_iff_eq_add.mp (height_step x k), ih, Finset.sum_range_succ,
          Int.cast_natCast]
        abel
    rw [zero_add, aux, ← winding_orient x, Finset.sum_range]
    simp [winding]
  intro j
  rw [show j+1+(n:ℤ) = j+n+1 by omega, sub_eq_iff_eq_add.mp (height_step x (j+n)),
    sub_eq_iff_eq_add.mp (height_step x j), Int.cast_add, Int.cast_natCast, Fin.natCast_self,
    add_zero]
  omega

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
