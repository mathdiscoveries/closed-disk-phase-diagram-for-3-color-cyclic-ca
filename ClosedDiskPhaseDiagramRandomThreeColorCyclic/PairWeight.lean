/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PairOrder

/-! # Evaluation of the interior order probability by signs -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

variable {k : Counts} (p : Mark k) (j : {i // i ≠ p})
local notation "A" => {i // i ≠ p}
local notation "W" => (fun i : A => sign k (Subtype.val i))
local notation "U" => (volume.restrict (Set.Ico (0:ℝ) 1))

theorem signed_sum {M : Type} [AddCommMonoid M] (k : Counts) (f : ℤ → M) :
    ∑ i, f (sign k i) =
      max k.1 k.2.1 • f 1 + min k.1 k.2.1 • f (-1) + k.2.2 • f 0 := by
  by_cases h : k.1 < k.2.1
  · simp [Fintype.sum_sum_type,sign,h,max_eq_right h.le,min_eq_left h.le,add_comm,
      add_assoc]
  simp [Fintype.sum_sum_type,sign,h,max_eq_left (le_of_not_gt h),min_eq_right (le_of_not_gt h),
    add_assoc]

theorem active_sum {M : Type} [AddCommMonoid M] (f : ℤ → M)
    (hf : sign k p ≠ 0 → f 0 = 0) :
    (∑ i ∈ active p j, f (W i)) + f (sign k j.val) + f (sign k p) =
      max k.1 k.2.1 • f 1 + min k.1 k.2.1 • f (-1) + k.2.2 • f 0 := by
  rw [← signed_sum,← omit_sum p (fun i => f (sign k i))]
  congr 1
  rw [← Finset.sum_erase_add Finset.univ (fun a : A => f (W a)) (Finset.mem_univ j)]
  congr 1
  rw [active,Finset.sum_filter,← Finset.filter_ne' Finset.univ j,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : sign k p = 0
  · simp [h]
  by_cases hi : W i = 0
  · simp [hi,hf h]
  simp [hi]

/-- Probability of the admissible interior orders for specified endpoint signs.
The two arguments of the bridge factor count nonnegative and negative marks left. -/
def pairWeight (k : Counts) (u v : ℤ) : ℝ :=
  if startEnd u v ∧ (↑(max k.1 k.2.1) : ℤ) - (min k.1 k.2.1 : ℕ) = u + v then
    bridgeFactor ((↑(max k.1 k.2.1) : ℝ) + (if u = 0 then (k.2.2:ℝ)-2 else -1))
      ((↑(min k.1 k.2.1) : ℝ) + u) 0
  else 0

theorem active_weight (hs : startEnd (sign k p) (sign k j.val))
    (hz : ∑ i ∈ active p j, W i = 0) :
    wordWeight W (active p j) =
      bridgeFactor ((↑(max k.1 k.2.1) : ℝ) + (if sign k p = 0 then (k.2.2:ℝ)-2 else -1))
        ((↑(min k.1 k.2.1) : ℝ) + sign k p) 0 := by
  have hb := active_sum p j (fun i => if i = -1 then (1:ℝ) else 0) (by norm_num)
  unfold wordWeight
  rw [hz,Int.cast_zero,← Finset.sum_boole,← Finset.sum_boole]
  have hc := sign_cases k p
  unfold startEnd at hs
  have hcases : (sign k p = -1 ∧ sign k j.val = 1) ∨
      (sign k p = 0 ∧ sign k j.val = 1) ∨ (sign k p = 0 ∧ sign k j.val = 0) := by omega
  congr 1
  · by_cases hp : sign k p = 0
    · have hu := active_sum p j (fun i => if i ≠ -1 then (1:ℝ) else 0) (by simp [hp])
      rcases hcases with ⟨h,_⟩|⟨_,h⟩|⟨_,h⟩
      · omega
      all_goals norm_num [hp,h] at hu ⊢; linarith
    have hj : sign k j.val = 1 := by omega
    have hm : sign k p = -1 := by omega
    have hu := active_sum p j (fun i => if i = 1 then (1:ℝ) else 0) (by norm_num)
    have hsum : (∑ i ∈ active p j, if W i ≠ -1 then (1:ℝ) else 0) =
        ∑ i ∈ active p j, if W i = 1 then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hn : sign k i.val ≠ 0 := (Finset.mem_filter.mp hi).2.2.resolve_left hp
      rcases sign_cases k i.val with h|h|h
      · norm_num [h]
      · exact (hn h).elim
      · norm_num [h]
    rw [hsum]
    norm_num [hj,hm] at hu ⊢
    linarith
  rcases hcases with ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩ <;> norm_num [h,h'] at hb ⊢ <;> linarith

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
