/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ForestCount
public import Mathlib.Analysis.Real.Pi.Wallis

/-! # Wallis estimates for the renewal counts -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Real Finset

/-- Central return probability in 2n fair steps. -/
def central (n : ℕ) : ℝ := n.centralBinom / (4:ℝ)^n

theorem central_pos (n : ℕ) : 0 < central n := by
  have := Nat.centralBinom_pos n
  unfold central
  positivity

theorem central_next (n : ℕ) :
    central (n+1) = central n * ((2*(n:ℝ)+1)/(2*n+2)) := by
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.succ_mul_centralBinom_succ n)
  push_cast at h
  rw [central,central,pow_succ]
  field_simp
  linear_combination 2*h

theorem central_wallis (n : ℕ) :
    central n ^ 2 * (2*n+1) * Wallis.W n = 1 := by
  induction n with
  | zero => simp [central,Wallis.W]
  | succ n ih =>
    rw [central_next,Wallis.W_succ,Nat.cast_succ]
    convert ih using 1
    field_simp
    ring

theorem central_scale :
    Tendsto (fun n : ℕ => √(2*(n:ℝ)+1)*central n) atTop (𝓝 (√(2/π))) := by
  have ht := (Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity)).sqrt
  rw [inv_div] at ht
  refine ht.congr fun n => ?_
  have h : (Wallis.W n)⁻¹ = (√(2*(n:ℝ)+1)*central n)^2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linear_combination central_wallis n
  rw [h,Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (central_pos n).le)]

theorem central_zero : Tendsto central atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => √(2*(n:ℝ)+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (show Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop from
      tendsto_atTop_mono (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]) tendsto_natCast_atTop_atTop)
  refine (central_scale.div_atTop h).congr fun n => ?_
  field_simp

theorem catalan_prob (n : ℕ) :
    (catalan n : ℝ)/4^n = 2*(central n-central (n+1)) := by
  have he : ((n:ℝ)+1)*catalan n = n.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  rw [central_next,central,← he]
  field_simp
  ring

theorem catalan_sum :
    Tendsto (fun n => ∑ i ∈ range n, (catalan i:ℝ)/4^i) atTop (𝓝 2) := by
  have h := ((tendsto_const_nhds (x := central 0)).sub central_zero).const_mul 2
  rw [show central 0 = 1 by simp [central],sub_zero,mul_one] at h
  refine h.congr fun n => ?_
  simp_rw [catalan_prob,← mul_sum]
  have ht := sum_range_sub central n
  rw [show central 0 = 1 by simp [central]] at ht
  rw [← neg_sub (central n),← ht,← sum_neg_distrib]
  simp only [neg_sub]

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
