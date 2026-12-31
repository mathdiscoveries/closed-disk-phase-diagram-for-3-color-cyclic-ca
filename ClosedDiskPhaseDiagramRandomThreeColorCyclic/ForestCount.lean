/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ForestBias
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Central binomial coefficients for unrestricted first-passage sequences -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Finset

theorem catalan_convolution (n : ℕ) :
    ∑ i ∈ range (n+1), (catalan i:ℝ) * (n-i).centralBinom =
    (n+1).centralBinom / (2:ℝ) := by
  let f := fun i => (catalan i:ℝ) * (n-i).centralBinom
  have h : 2 * ∑ i ∈ range (n+1), f i = ((n+1).centralBinom:ℝ) := by
    rw [two_mul]
    conv_lhs => rhs; rw [← sum_range_reflect f]
    rw [← sum_add_distrib,← succ_mul_catalan_eq_centralBinom,catalan_succ]
    push_cast
    rw [← Finset.sum_range (fun i => (catalan i:ℝ) * catalan (n-i)),mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hil := Nat.le_of_lt_succ (mem_range.mp hi)
    dsimp only [f]
    rw [Nat.sub_sub_self hil,← succ_mul_catalan_eq_centralBinom,
      ← succ_mul_catalan_eq_centralBinom]
    push_cast [hil]
    ring
  change ∑ i ∈ range (n+1), f i = _
  linarith

theorem catalan_extra (n : ℕ) :
    (n+1).centralBinom / (4:ℝ) + catalan n / 2 = n.centralBinom := by
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.succ_mul_centralBinom_succ n)
  have h' : ((n:ℝ)+1)*catalan n = n.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  push_cast at h
  apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
  linarith

theorem total_one {n : ℕ} (hn : 0 < n) :
    pool 1 n (fun _ => True) = ∑ j ∈ range ((n+1)/2), (catalan j:ℝ) *
      pool 1 (n-(2*j+1)) (fun _ => True) := by
  unfold pool
  rw [sum_forests hn]
  refine sum_congr rfl fun j _ => ?_
  simp only [ite_true,factor,Nat.ascFactorial_zero,Nat.cast_one,sum_const,card_bridges,nsmul_eq_mul]

theorem total_empty : pool 1 0 (fun _ => True) = 1 := by
  have h : forests 0 = {[]} := by
    ext s
    rw [mem_forests,List.length_eq_zero_iff,Finset.mem_singleton]
    exact encode_inj.eq_iff (a := s) (b := [])
  simp [pool,h,factor]

theorem total_parity (n : ℕ) :
    pool 1 (2*n+1) (fun _ => True) = n.centralBinom ∧
    pool 1 (2*n+2) (fun _ => True) = (n+1).centralBinom / (2:ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have odd : pool 1 (2*n+1) (fun _ => True) = n.centralBinom := by
      rw [total_one (by omega),show (2*n+1+1)/2 = n+1 by omega]
      conv_rhs => rw [← catalan_extra n,show (n+1).centralBinom / (4:ℝ) =
        (n+1).centralBinom / (2:ℝ) / 2 by ring,← catalan_convolution n]
      rw [sum_range_succ,sum_range_succ,add_div,sum_div]
      simp only [tsub_self,total_empty,Nat.centralBinom_zero,Nat.cast_one,mul_one]
      rw [add_assoc,add_halves]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [show 2*n+1-(2*i+1) = 2*(n-i-1)+2 by omega,(ih (n-i-1) (by omega)).2,
        show n-i-1+1 = n-i by omega]
      ring
    refine ⟨odd,?_⟩
    rw [total_one (by omega),show (2*n+2+1)/2 = n+1 by omega,← catalan_convolution]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show 2*n+2-(2*i+1) = 2*(n-i)+1 by omega]
    by_cases he : i = 0
    · rw [he,tsub_zero,odd]
    rw [(ih (n-i) (by omega)).1]

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
