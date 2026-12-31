/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Peak

/-! # Endpoint values and peak comparison inside a loop -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing

variable {n m : ℕ} [NeZero n] [NeZero m] {x : Fin n → Fin 3} {H : ℤ → ℤ}

theorem summit (hh : ∀ j : ℤ, H (j+1)-H j = edge x j)
    (b s : ℤ) (hs : s = 1 ∨ s = -1) (e : Fin m → Fin n)
    (he : ∀ j : Fin m, e j = ((b + s*j.val : ℤ) : Fin n))
    {a : Fin 3} (hx : downLoop a (x ∘ e)) :
    x b = a ∧ x ((b+s*(m-1:ℤ) : ℤ) : Fin n) = a ∧ H (b+s*(m-1)) < H b ∧
    (∀ i : Fin m, H (b+s*i.val) ≤ H (b+s*(m-1)) + excess (x ∘ e)) ∧
      ∃ i : Fin m, H (b+s*i.val) = H (b+s*(m-1)) + excess (x ∘ e) := by
  have hm := NeZero.pos m
  have hl : (⟨m-1,by omega⟩ : Fin m) = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [← Fin.cast_val_eq_self (⟨m-1,by omega⟩ : Fin m)]
    change ((m-1:ℕ):Fin m) + 1 = 0
    rw [← Nat.cast_add_one,Nat.sub_add_cancel hm,Fin.natCast_self]
  have h0 := he 0
  have h1 := he ⟨m-1,by omega⟩
  simp only [Fin.val_zero,Nat.cast_zero,mul_zero,add_zero] at h0
  simp only [Nat.cast_sub hm,Nat.cast_one] at h1
  rw [hl] at h1
  have hv := block_level x hh b s hs e he
  have hw := hv (m-1) (by omega)
  rw [Nat.cast_sub hm,Nat.cast_one,last_level hx] at hw
  refine ⟨by rw [← h0]; exact hx.1,by rw [← h1]; exact hx.2.1,
    by rw [hw]; exact add_lt_of_neg_right _ hx.2.2,?_,?_⟩
  · intro i
    rw [hv i.val i.isLt,hw]
    linarith [(peak_bounds (x ∘ e)).1 i]
  obtain ⟨i,hi⟩ := (peak_bounds (x ∘ e)).2
  exact ⟨i,by rw [hv i.val i.isLt,hw,hi]; ring⟩

theorem glue_height (hh : ∀ j : ℤ, H (j+1)-H j = edge x j)
    {a : Fin 3} {b c : ℤ} (hb : x b = a) (hc : x c = a) (he : b+1 = c) :
    H b = H c := by
  subst c
  have h := hh b
  rw [Int.cast_add,Int.cast_one] at hc
  simp [edge,hb,hc] at h
  omega

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
