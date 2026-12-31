/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.LoopBound

/-! # A comparison of heights for blocks read from either end -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing

variable {n m : ℕ} [NeZero n] [NeZero m]

/-- Maximum height relative to the end of a loop. -/
def excess (x : Fin m → Fin 3) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m => level x i.val - winding x)

theorem peak_bounds (x : Fin m → Fin 3) :
    (∀ i : Fin m, level x i.val - winding x ≤ excess x) ∧
      ∃ i : Fin m, excess x = level x i.val - winding x := by
  refine ⟨fun i => Finset.le_sup' (fun i : Fin m => level x i.val - winding x)
    (Finset.mem_univ i),?_⟩
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin m => level x i.val - winding x)
  exact ⟨i,h⟩

theorem last_level {a : Fin 3} {x : Fin m → Fin 3} (hx : downLoop a x) :
    level x (m-1) = winding x := by
  have he : ((m-1:ℕ) : Fin m) = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [← Nat.cast_add_one,Nat.sub_add_cancel (NeZero.pos m),Fin.natCast_self]
  have ht := level_succ x (m-1)
  rw [Nat.sub_add_cancel (NeZero.pos m),level_end,he] at ht
  simpa [edge,hx.1,hx.2.1] using ht.symm

theorem raw_height (x : Fin n → Fin 3) :
    ∃ H : ℤ → ℤ, (∀ j : ℤ, H (j+1)-H j = edge x j) ∧
      (H = height x ∨ H = fun j => height x (-j)) := by
  by_cases hw : winding x < 0
  · refine ⟨fun j => height x (-j),?_,Or.inr rfl⟩
    intro j
    have he := height_step x (-(j+1))
    rw [show -(j+1)+1 = -j by ring] at he
    rw [← neg_sub,he]
    have hb : (-((-(j+1) : ℤ) : Fin n)) = (j:Fin n)+1 := by simp
    simp only [oriented,ite_eq_left hw,edge,show ∀ b : Fin n, -(b + 1) = -b + -1 by
      intro b; abel,hb,add_neg_cancel_right]
    exact (edge_back _ _).symm
  refine ⟨height x,?_,Or.inl rfl⟩
  intro j
  simpa only [oriented,ite_eq_right hw] using height_step x j

theorem block_level (x : Fin n → Fin 3) {H : ℤ → ℤ}
    (hh : ∀ j : ℤ, H (j+1)-H j = edge x j)
    (b : ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) (e : Fin m → Fin n)
    (he : ∀ j : Fin m, e j = ((b + s*j.val : ℤ) : Fin n)) (i : ℕ) (hi : i < m) :
    H (b+s*i) = H b + level (x ∘ e) i := by
  induction i with
  | zero => simp [level]
  | succ i ih =>
    have hu : e (i:Fin m) = ((b + s*i : ℤ) : Fin n) := by
      rw [he,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    have hv : e ((i:Fin m)+1) = ((b + s*(i+1) : ℤ) : Fin n) := by
      rw [← Nat.cast_add_one,he,Fin.val_natCast,Nat.mod_eq_of_lt hi,Nat.cast_add,Nat.cast_one]
    rw [level_succ,← add_assoc,← ih (by omega),Nat.cast_succ]
    apply sub_eq_iff_eq_add'.mp
    simp only [edge,Function.comp_apply,hu,hv]
    rcases hs with rfl|rfl
    · simpa only [one_mul,← add_assoc,edge,Int.cast_add,Int.cast_one] using hh (b+i)
    rw [← neg_sub,show b + -1*(i+1) = b + -1*i - 1 by ring]
    have h := hh (b + -1*i - 1)
    rw [sub_add_cancel] at h
    rw [h]
    simp only [edge,Int.cast_sub,Int.cast_one,sub_add_cancel]
    exact (edge_back _ _).symm

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
