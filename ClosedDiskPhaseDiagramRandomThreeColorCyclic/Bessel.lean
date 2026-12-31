/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Definitions
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Bessel series and the removable singularity at one -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

/-- Exponential majorant after dropping one factorial. -/
theorem bessel_majorant (a y z : ℝ) (hy : |y| ≤ z) (k : ℕ) :
    ‖a * y^k / ((k.factorial : ℝ) * (k+1).factorial)‖ ≤
      |a| * (z^k / (k.factorial : ℝ)) := by
  have hk : (1 : ℝ) ≤ (k+1).factorial := by exact_mod_cast Nat.factorial_pos (k+1)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg (show
      0 ≤ (k.factorial : ℝ) * (k+1).factorial by positivity), ← div_div,
      ← mul_div_assoc]
  exact (div_le_self (by positivity) hk).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hy _) (abs_nonneg _)) (by positivity))

theorem bessel_ratio_expansion (a x : ℝ) (hx : x ≤ 1) :
    besselRatio a x = ∑' k : ℕ, a * (a^2 * (1-x))^k /
      ((k.factorial : ℝ) * (k+1).factorial) := by
  unfold besselRatio
  split_ifs with he
  · subst x
    rw [tsum_eq_single 0]
    · norm_num
    intro k hk
    simp [zero_pow hk]
  have hp : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx he)
  have hn := (Real.sqrt_pos.mpr hp).ne'
  rw [besselOne, ← tsum_div_const]
  apply tsum_congr
  intro k
  rw [show 2*a*Real.sqrt (1-x)/2 = a*Real.sqrt (1-x) by ring,
    pow_succ, pow_mul, mul_pow a (Real.sqrt _), Real.sq_sqrt hp.le]
  field_simp
/-- The paper's proposition "Bessel series and removable endpoint".
Convergence of the defining Bessel series and continuity of
the extended quotient up to the right endpoint. -/
theorem bessel_extension :
    (∀ w : ℝ, HasSum (fun k : ℕ =>
      (w/2)^(2*k+1) / ((k.factorial : ℝ) * (k+1).factorial)) (besselOne w)) ∧
    (∀ a : ℝ≥0, ContinuousOn (besselRatio a) (Set.Icc 0 1) ∧ besselRatio a 1 = a) := by
  constructor
  · intro w
    apply Summable.hasSum
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial |(w/2)^2|).mul_left |w/2|) ?_
    intro k
    rw [pow_succ, pow_mul, mul_comm _ (w/2)]
    exact bessel_majorant _ _ _ le_rfl _
  intro a
  refine ⟨?_, by simp [besselRatio]⟩
  have hc : ContinuousOn (fun x : ℝ => ∑' k : ℕ, (a:ℝ) * ((a:ℝ)^2 * (1-x))^k /
      ((k.factorial : ℝ) * (k+1).factorial)) (Set.Icc 0 1) := by
    refine continuousOn_tsum (fun k => by fun_prop)
      ((Real.summable_pow_div_factorial ((a:ℝ)^2)).mul_left |(a:ℝ)|) ?_
    intro k x hx
    apply bessel_majorant
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx.2))]
    exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ hx.1)
  exact hc.congr (fun x hx => bessel_ratio_expansion a x hx.2)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
