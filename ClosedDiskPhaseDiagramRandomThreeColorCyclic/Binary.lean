/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Transient

/-! # Records for configurations with two adjacent colors -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


open Fin.CommRing
variable {n : ℕ} [NeZero n] {x : Fin n → Fin 3} {a : Fin 3}

/-- The two-level potential telescopes even across the closing edge. -/
theorem binary_edge (hx : ∀ i, x i = a ∨ x i = a+1) (i : Fin n) :
    edge x i = (if x (i+1) = a+1 then (1:ℤ) else 0) -
      (if x i = a+1 then 1 else 0) := by
  have h (u v w : Fin 3) (hu : u = w ∨ u = w+1) (hv : v = w ∨ v = w+1) :
      (if v = u then (0:ℤ) else if v = u+1 then 1 else -1) =
      (if v = w+1 then (1:ℤ) else 0) - (if u = w+1 then 1 else 0) := by
    revert u v w
    decide
  exact h _ _ _ (hx i) (hx (i+1))

theorem binary_winding (hx : ∀ i, x i = a ∨ x i = a+1) : winding x = 0 := by
  simp_rw [winding,binary_edge hx,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1)
    (fun i => if x i = a+1 then (1:ℤ) else 0))

theorem binary_records (hx : ∀ i, x i = a ∨ x i = a+1) (hh : ∃ i, x i = a+1) (i : ℤ) :
    i ∈ records (height x) ↔ x (i : Fin n) = a+1 := by
  have ho : oriented x = x := by simp [oriented,binary_winding hx]
  let u := fun j : ℤ => if x (j : Fin n) = a+1 then (1:ℤ) else 0
  have he (j : ℤ) : height x j - u j = height x 0 - u 0 := by
    refine all_int_of_step (P := fun z => height x z - u z = height x 0 - u 0) rfl (fun k => ?_) j
    have ht := height_step x k
    rw [ho,binary_edge hx] at ht
    simp only [u,Int.cast_add,Int.cast_one]
    omega
  constructor
  · intro hi
    obtain ⟨j,hj⟩ := hh
    let k : ℤ := i - (((i : Fin n) - j).val : ℤ)
    have hk : (k : Fin n) = j := by simp [k]
    have hu : u k = 1 := by simp [u,hk,hj]
    have hm := hi k (sub_le_self _ (by positivity))
    by_contra hn
    have hz : u i = 0 := by simp [u,hn]
    linarith [he i,he k]
  intro hi j _
  have hu : u i = 1 := by simp [u,hi]
  have hv : u j ≤ 1 := by unfold u; split <;> norm_num
  linarith [he i,he j]

theorem constant_tau (hx : ∀ i, x i = a) : tau x = 0 := by
  have hs : step x = x := by
    funext i
    have h : a ≠ a+1 := (by decide : ∀ b : Fin 3, b ≠ b+1) a
    simp [step,hx,h]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (show 0 ∈
    {t : ℕ | ∃ s : ℕ, 0 < s ∧ step^[t+s] x = step^[t] x} from ⟨1,one_pos,hs⟩))

/-- The positive representative of the directed difference, allowing a full turn. -/
def forwardSteps (u v : Fin n) : ℕ := if u.val < v.val then v.val-u.val else n+v.val-u.val

theorem forward_bounds (u v : Fin n) :
    0 < forwardSteps u v ∧ forwardSteps u v ≤ n ∧ u + (forwardSteps u v : Fin n) = v := by
  unfold forwardSteps
  split_ifs with h
  · refine ⟨by omega,by omega,?_⟩
    rw [Nat.cast_sub h.le,Fin.cast_val_eq_self,Fin.cast_val_eq_self]
    abel
  refine ⟨by omega,by omega,?_⟩
  rw [Nat.cast_sub (by omega),Nat.cast_add, Fin.natCast_self,Fin.cast_val_eq_self,
    Fin.cast_val_eq_self]
  abel

theorem forward_unique (u v : Fin n) (r : ℕ) (hr : 0 < r) (hn : r ≤ n)
    (he : u + (r : Fin n) = v) : forwardSteps u v = r := by
  obtain ⟨hp,hu,h⟩ := forward_bounds u v
  have hc := add_left_cancel (h.trans he.symm)
  have hh := congrArg Fin.val hc
  rw [Fin.val_natCast,Fin.val_natCast] at hh
  rcases hu.eq_or_lt with hl|hl <;> rcases hn.eq_or_lt with hm|hm
  · omega
  · rw [hl,Nat.mod_self,Nat.mod_eq_of_lt hm] at hh
    omega
  · rw [hm,Nat.mod_self,Nat.mod_eq_of_lt hl] at hh
    omega
  rwa [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hm] at hh

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
