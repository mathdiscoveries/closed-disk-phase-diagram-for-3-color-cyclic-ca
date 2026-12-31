/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ForestSum

/-! # Size-biased deletion and factorial weights -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Finset

/-- Cyclic weight before the first selection and multiplicity after k selections. -/
def factor : ℕ → ℕ → ℝ
  | 0, w => 1 / w
  | k+1, w => (w+1).ascFactorial k

theorem factor_pos (k w : ℕ) : 0 ≤ factor k w := by
  cases k <;> rw [factor] <;> positivity

theorem factor_step (k w : ℕ) :
    (↑(w+1:ℕ) : ℝ) * factor k (w+1) = factor (k+1) w := by
  cases k with
  | zero =>
    rw [factor,factor,Nat.ascFactorial_zero,Nat.cast_one]
    field_simp
  | succ k =>
    rw [factor,factor,← Nat.cast_mul,Nat.succ_ascFactorial,Nat.ascFactorial_succ]

/-- Weighted count of sequences satisfying the specified event. -/
def pool (k n : ℕ) (P : List DyckWord → Prop) : ℝ :=
  ∑ s ∈ forests n, if P s then factor k s.length else 0

theorem pool_nonneg (k n : ℕ) (P : List DyckWord → Prop) : 0 ≤ pool k n P := by
  apply sum_nonneg
  intros
  split
  · exact factor_pos _ _
  exact le_rfl

theorem pool_step (k : ℕ) {n : ℕ} (hn : 0 < n) (P : List DyckWord → Prop)
    (hp : ∀ s t, List.Perm s t → (P s ↔ P t)) :
    (n:ℝ) * pool k n P =
      ∑ j ∈ range ((n+1)/2), (↑(2*j+1:ℕ) : ℝ) *
        ∑ d ∈ bridges j, pool (k+1) (n-(2*j+1)) (fun s => P (d::s)) := by
  unfold pool
  rw [forest_average n _ (by intro s t h; simp only [hp s t h,h.length_eq]),sum_forests hn]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have he : firstSize (d::s) = 2*j+1 := by
    simp [firstSize,block_length,mem_bridges.mp hd]
  rw [he,List.length_cons]
  split
  · rw [mul_comm (↑(s.length+1) : ℝ),mul_assoc,factor_step]
  · simp

theorem factor_sum (k w : ℕ) :
    factor (k+2) w = ((k:ℝ)+1) * ∑ i ∈ range (w+1), factor (k+1) i := by
  induction w with
  | zero => simp [factor,Nat.ascFactorial_succ,add_comm]
  | succ w ih =>
    rw [sum_range_succ,mul_add,← ih,← factor_step (k+1) w]
    rw [factor,factor,Nat.ascFactorial_succ]
    push_cast
    ring

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
