/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.RunCode

/-! # Exact height changes between successive visits to color zero -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n] {x : Fin n → Fin 3} {H : ℤ → ℤ}
    (hs : ∀ i : ℤ, H (i+1) - H i = edge x (i:Fin n))

include hs

theorem run_partial {a b : ℤ} (ha : x a = 0) (hab : a < b)
    (hc : ∀ j : ℤ, a < j → j ≤ b → x j ≠ 0) :
    H b - H a = (x b).val - 3 * ((↑(x (↑(a+1:ℤ))).val:ℤ) - 1) := by
  suffices ∀ k : ℕ, a+1+k ≤ b →
      H (a+1+k) - H a = (x (↑(a+1+k:ℤ))).val -
        3 * ((↑(x (↑(a+1:ℤ))).val:ℤ) - 1) by
    have h := this (b-(a+1)).toNat (by omega)
    rwa [show a+1+↑(b-(a+1)).toNat=b by omega] at h
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.cast_zero,add_zero,hs,edge,ha,Int.cast_add,Int.cast_one]
    have hz := hc (a+1) (by omega) (by omega)
    rw [Int.cast_add,Int.cast_one] at hz
    generalize x ((a:Fin n)+1) = c at *
    fin_cases c <;> norm_num at *
  | succ k ih =>
    rw [Nat.cast_succ]
    rw [← add_assoc]
    intro hk
    have hi := ih (by omega)
    let j : ℤ := a+1+k
    have he : H (j+1) - H j = ((x (↑(j+1:ℤ))).val:ℤ) - (x j).val := by
      rw [hs,edge,Int.cast_add j 1,Int.cast_one]
      have hl := hc j (by unfold j; omega) (by unfold j; omega)
      have hr := hc (j+1) (by unfold j; omega) (by unfold j; omega)
      rw [Int.cast_add,Int.cast_one] at hr
      generalize x ((j:Fin n)+1) = c at *
      generalize x (j:Fin n) = d at *
      fin_cases c <;> fin_cases d <;> norm_num at *
    unfold j at he
    omega

theorem run_height {a b : ℤ} (ha : x a = 0) (hb : x b = 0) (hab : a < b)
    (hc : ∀ j : ℤ, a < j → j < b → x j ≠ 0) :
    H b - H a = 3 * runCode Finset.univ x b := by
  have hl : runLength x b = (b-a).toNat := by
    apply length_eq
    refine ⟨hb,by omega,?_,?_⟩
    · rw [← Int.cast_natCast,← Int.cast_sub,show b-↑(b-a).toNat=a by omega,ha]
    intro k hk hk'
    rw [← Int.cast_natCast,← Int.cast_sub]
    exact hc _ (by omega) (by omega)
  simp only [runCode,hl,Finset.mem_univ,ite_true]
  by_cases he : b = a+1
  · subst b
    rw [Int.cast_add,Int.cast_one] at hb
    rw [hs,edge,ha]
    simp [hb]
  have h := run_partial hs ha (show a < b-1 by omega) (fun j hj hj' => hc j hj (by omega))
  have he' : H b - H (b-1) = 2*((x (↑(b-1:ℤ))).val:ℤ) - 3 := by
    have ht := hs (b-1)
    rw [sub_add_cancel,edge,Int.cast_sub,Int.cast_one,sub_add_cancel,hb] at ht
    have hz := hc (b-1) (by omega) (by omega)
    rw [Int.cast_sub,Int.cast_one] at hz ⊢
    generalize x ((b:Fin n)-1) = c at *
    fin_cases c <;> norm_num at * <;> omega
  rw [Int.cast_sub,Int.cast_one] at h he'
  split
  · rw [← Int.cast_natCast (R := Fin n) ((b-a).toNat-1),← Int.cast_sub,show b-↑((b-a).toNat-1)=a+1 by omega]
    omega
  have heq : b-1 = a+1 := by omega
  rw [← heq,Int.cast_sub,Int.cast_one] at h
  omega

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
