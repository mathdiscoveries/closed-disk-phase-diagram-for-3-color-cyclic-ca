/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Bessel
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SurvivalSplit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Integrating the exponential and Bessel expansions on the unit interval -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem integral_weight (n : ℕ) :
    (∫ x in (0:ℝ)..1, x * (1-x)^n) = 1 / ((n:ℝ)+1) / (n+1+1) := by
  have he (m : ℕ) : (∫ x in (0:ℝ)..1, (1-x)^m) = 1/((m:ℝ)+1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun y : ℝ => y^m),integral_pow]
    simp
  have h (m : ℕ) : IntervalIntegrable (fun x : ℝ => (1-x)^m) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => (1-x)^m)).intervalIntegrable _ _
  simp_rw [show ∀ x : ℝ, x * (1-x)^n = (1-x)^n - (1-x)^(n+1) by
    intro x; rw [pow_succ]; ring]
  rw [intervalIntegral.integral_sub (h _) (h _),he,he,Nat.cast_add_one]
  field_simp
  ring

theorem integrate_expansion (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (B : ℕ → ℝ)
    (hf : ∀ n, Continuous (f n)) (hb : Summable B)
    (hle : ∀ n, ∀ x ∈ Set.Icc (0:ℝ) 1, ‖f n x‖ ≤ B n)
    (hg : ∀ x ∈ Set.Icc (0:ℝ) 1, g x = ∑' n, f n x) :
    (∫ x in (0:ℝ)..1, g x) = ∑' n, ∫ x in (0:ℝ)..1, f n x := by
  have hi : Set.uIoc (0:ℝ) 1 ⊆ Set.Icc 0 1 := by
    rw [Set.uIoc_of_le zero_le_one]
    exact Set.Ioc_subset_Icc_self
  symm
  apply HasSum.tsum_eq
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => B n)
    (fun i => (hf i).aestronglyMeasurable)
    (fun n => ae_of_all _ fun x hx => hle n x (hi hx)) (ae_of_all _ fun _ _ => hb)
    intervalIntegrable_const (ae_of_all _ fun x hx => ?_)
  rw [hg x (hi hx)]
  exact (Summable.of_norm_bounded hb (fun n => hle n x (hi hx))).hasSum

theorem exponential_moment (b : ℝ) (hb : 0 ≤ b) (k : ℕ) :
    (∫ x in (0:ℝ)..1, x * Real.exp (-b*x) * (1-x)^k) =
      ∑' r : ℕ, (Real.exp (-b) * b^r / r.factorial) *
        (1 / ((k:ℝ)+r+1) / (k+r+1+1)) := by
  let f := fun (r : ℕ) (x : ℝ) => (Real.exp (-b) * b^r / r.factorial) *
    (x * (1-x)^(k+r))
  rw [integrate_expansion f _ _ (fun r => by unfold f; fun_prop)
    ((Real.summable_pow_div_factorial b).mul_left (Real.exp (-b))) ?_ ?_]
  · apply tsum_congr
    intro r
    unfold f
    rw [intervalIntegral.integral_const_mul,integral_weight,Nat.cast_add]
  · intro r x hx
    have hv := sub_nonneg.mpr hx.2
    have hx0 := hx.1
    unfold f
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_left (by positivity) hx.2).trans (pow_le_one₀ hv (sub_le_self _ hx.1)))
  · intro x _
    have he := NormedSpace.expSeries_div_hasSum_exp (b*(1-x))
    rw [← Real.exp_eq_exp_ℝ] at he
    rw [show -b*x = -b + b*(1-x) by ring,Real.exp_add,← he.tsum_eq,
      ← tsum_mul_left,← tsum_mul_left,← tsum_mul_right]
    apply tsum_congr
    intro r
    unfold f
    rw [mul_pow,pow_add]
    ring

theorem bessel_moment (a b : ℝ) (hb : 0 ≤ b) :
    (∫ x in (0:ℝ)..1, x * Real.exp (-b*x) * besselRatio a x) =
      ∑' k : ℕ, (a * (a^2)^k / ((k.factorial:ℝ)*(k+1).factorial)) *
        (∫ x in (0:ℝ)..1, x * Real.exp (-b*x) * (1-x)^k) := by
  let f := fun (k : ℕ) (x : ℝ) => x * Real.exp (-b*x) *
    (a * (a^2*(1-x))^k / ((k.factorial:ℝ)*(k+1).factorial))
  rw [integrate_expansion f _ _ (fun k => by unfold f; fun_prop)
    ((Real.summable_pow_div_factorial (a^2)).mul_left |a|) ?_ ?_]
  · apply tsum_congr
    intro k
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    unfold f
    rw [mul_pow]
    ring
  · intro k x hx
    have he : Real.exp (-b*x) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hx.1)
    unfold f
    rw [norm_mul]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) (bessel_majorant _ _ _ ?_ _)
    · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx.1 (Real.exp_pos _).le)]
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hx.2).trans he
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx.2))]
    exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ hx.1)
  · intro x hx
    rw [bessel_ratio_expansion a x hx.2,← tsum_mul_left]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
