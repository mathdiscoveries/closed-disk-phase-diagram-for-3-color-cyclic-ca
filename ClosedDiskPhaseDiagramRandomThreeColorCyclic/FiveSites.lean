/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BlockMass

/-! # Disjoint sites for five independent samples -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing

/-- Read the two blocks on the right from right to left. -/
def fiveSites {n m : ℕ} (hm : 5*m ≤ n) (i : Fin 5) (j : Fin m) : Fin n :=
  let u := if i.val < 3 then j else j.rev
  ⟨i.val*m + u.val,by
    have h := Nat.mul_le_mul_right m (show i.val+1 ≤ 5 by omega)
    rw [Nat.succ_mul] at h
    omega⟩

theorem five_disjoint {n m : ℕ} (hm : 5*m ≤ n) :
    Function.Injective (Function.uncurry (fiveSites hm)) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ he
  have h := congrArg Fin.val he
  simp only [Function.uncurry,fiveSites] at h
  have hi : i = u := by
    apply Fin.ext
    have hj := (if i.val < 3 then j else j.rev).isLt
    have hv := (if u.val < 3 then v else v.rev).isLt
    rcases lt_trichotomy i.val u.val with l|l|l
    · have hi := Nat.mul_le_mul_right m l
      rw [Nat.succ_mul] at hi
      omega
    · exact l
    · have hi := Nat.mul_le_mul_right m l
      rw [Nat.succ_mul] at hi
      omega
  subst u
  have he' := Fin.ext (Nat.add_left_cancel h)
  split at he' <;> simp_all

theorem five_at {n m : ℕ} [NeZero n] (hm : 5*m ≤ n) (i : Fin 5) (j : Fin m) :
    fiveSites hm i j = ((if i.val < 3 then (i.val:ℤ)*m + j.val
      else (i.val+1:ℤ)*m - 1 - j.val : ℤ) : Fin n) := by
  have h : (↑((fiveSites hm i j).val) : ℤ) =
      (if i.val < 3 then (i.val:ℤ)*m + j.val else (i.val+1:ℤ)*m - 1 - j.val) := by
    simp only [fiveSites]
    split <;> simp [Fin.val_rev]
    nlinarith [j.isLt]
  rw [← h,Int.cast_natCast,Fin.cast_val_eq_self]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
