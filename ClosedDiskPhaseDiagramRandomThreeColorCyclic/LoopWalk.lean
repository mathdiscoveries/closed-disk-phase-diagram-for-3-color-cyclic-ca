/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Transient

/-! # Height changes under reversal and a local switch -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- The unnormalized partial sums of an unoriented word. -/
def level (x : Fin n → Fin 3) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range i, edge x (j : Fin n)

theorem level_succ (x : Fin n → Fin 3) (i : ℕ) :
    level x (i+1) = level x i + edge x (i : Fin n) := by simp [level,Finset.sum_range_succ]

theorem level_end (x : Fin n → Fin 3) : level x n = winding x := by
  rw [level,winding,Finset.sum_range]
  simp

theorem edge_back (a b : Fin 3) :
    (if b = a then 0 else if b = a+1 then 1 else -1 : ℤ) =
     -(if a = b then 0 else if a = b+1 then 1 else -1) := by
  exact (by decide : ∀ a b : Fin 3,
    (if b = a then 0 else if b = a+1 then 1 else -1 : ℤ) =
     -(if a = b then 0 else if a = b+1 then 1 else -1)) a b

theorem reverse_sum (x : Fin n → Fin 3) :
    winding (fun i => x (-i)) = -winding x := by
  let e : Equiv.Perm (Fin n) := Function.Involutive.toPerm (fun i => -i-1)
    (by intro i; dsimp; abel)
  unfold winding
  rw [← Equiv.sum_comp e (edge x), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : e i = -i-1 := rfl
  simp only [edge,he,neg_add_cancel_right,neg_add_rev,sub_eq_add_neg,add_comm (-1 : Fin n)]
  exact edge_back _ _

theorem switch_sum (x : Fin n → Fin 3) (i : ℕ) (hi : i+3 < n) (a : Fin 3)
    (h₀ : x (i : Fin n) = a) (h₁ : x ((i+1:ℕ) : Fin n) = a+1)
    (h₂ : x ((i+2:ℕ) : Fin n) = a+2) (h₃ : x ((i+3:ℕ) : Fin n) = a) :
    winding (x ∘ Equiv.swap ((i+1:ℕ) : Fin n) ((i+2:ℕ) : Fin n)) = winding x - 6 := by
  let e := Equiv.swap ((i+1:ℕ) : Fin n) ((i+2:ℕ) : Fin n)
  let y := x ∘ e
  have he (j : ℕ) (hj : j < n) (h : j ≠ i+1) (h' : j ≠ i+2) : y j = x j := by
    have hc (k : ℕ) (hk : k < n) (hne : j ≠ k) : (j : Fin n) ≠ (k : Fin n) := by
      intro hh
      apply hne
      simpa [Fin.val_natCast,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk] using congrArg Fin.val hh
    exact congrArg x (Equiv.swap_apply_of_ne_of_ne (hc _ (by omega) h) (hc _ (by omega) h'))
  have hed (j : ℕ) (hj : j < n) (h : j < i ∨ i+3 ≤ j) :
      edge y j = edge x j := by
    have h0 := he j hj (by omega) (by omega)
    have h1 : y ((j:Fin n)+1) = x ((j:Fin n)+1) := by
      rw [← Nat.cast_add_one]
      by_cases hk : j+1 < n
      · exact he _ hk (by omega) (by omega)
      rw [show j+1 = n by omega,Fin.natCast_self]
      exact he 0 (by omega) (by omega) (by omega)
    simp only [edge,h0,h1]
  have hs : level y i = level x i := Finset.sum_congr rfl fun j hj =>
    hed j (by simp at hj; omega) (Or.inl (Finset.mem_range.mp hj))
  have hd : level y (i+3) = level x (i+3) - 6 := by
    have hy₀ := (he i (by omega) (by omega) (by omega)).trans h₀
    have hy₁ : y ((i+1:ℕ) : Fin n) = a+2 := by simp only [y,Function.comp_apply,e,Equiv.swap_apply_left,h₂]
    have hy₂ : y ((i+2:ℕ) : Fin n) = a+1 := by simp only [y,Function.comp_apply,e,Equiv.swap_apply_right,h₁]
    have hy₃ := (he (i+3) hi (by omega) (by omega)).trans h₃
    simp only [level_succ,hs,edge,← Nat.cast_add_one,h₀,h₁,h₂,h₃,hy₀,hy₁,hy₂,hy₃]
    fin_cases a <;> norm_num [Fin.reduceAdd] <;> ring
  have htail (k : ℕ) (hk : i+3 ≤ k) (hk' : k ≤ n) : level y k = level x k - 6 := by
    induction k, hk using Nat.le_induction with
    | base => exact hd
    | succ k hk ih =>
      rw [level_succ,level_succ,ih (by omega),hed k (by omega) (Or.inr hk)]
      ring
  rw [← level_end,← level_end]
  exact htail n hi.le le_rfl

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
