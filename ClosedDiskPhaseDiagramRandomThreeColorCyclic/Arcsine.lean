/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BetaMoments
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integrating the reciprocal against the arcsine law -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


local notation "D" => betaPDF (1/2) (1/2)
local notation "T" => (fun y : ℝ => -2 / Real.pi * Real.sqrt ((1-y)/y))
local notation "U" => (fun y : ℝ => ENNReal.toReal (D y) * y⁻¹)

theorem arcsine_value {y : ℝ} (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    (D y).toReal = 1 / Real.pi * (Real.sqrt y)⁻¹ * (Real.sqrt (1-y))⁻¹ := by
  have h : (0:ℝ) < 1/2 := by norm_num
  rw [betaPDF, ENNReal.toReal_ofReal (betaPDFReal_pos hy.1 hy.2 h h).le,
    betaPDFReal, ite_eq_left (show 0 < y ∧ y < 1 from hy), beta, Real.Gamma_one_half_eq,
    show (1:ℝ)/2+1/2 = 1 by norm_num, Real.Gamma_one, div_one,
    Real.mul_self_sqrt Real.pi_pos.le,
    show (1:ℝ)/2 - 1 = -(1/2) by norm_num,
    Real.rpow_neg hy.1.le, Real.rpow_neg (sub_nonneg.mpr hy.2.le),
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

theorem arcsine_deriv {y : ℝ} (hy : y ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt T (U y) y := by
  have ha := hy.1
  have hb := sub_pos.mpr hy.2
  have hd := (((((hasDerivAt_id' y).const_sub 1).div (hasDerivAt_id' y) ha.ne').sqrt
    (div_pos hb ha).ne').const_mul (-2 / Real.pi))
  convert hd using 1
  simp only [Pi.div_apply]
  rw [arcsine_value hy, Real.sqrt_div hb.le]
  have hp := Real.pi_pos
  have hs := Real.sqrt_pos.mpr ha
  have ht := Real.sqrt_pos.mpr hb
  field_simp
  nlinarith [Real.sq_sqrt ha.le]

theorem arcsine_interval {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    ∫ y in x..1, U y = 2 / Real.pi * Real.sqrt ((1-x)/x) := by
  have hc : ContinuousOn T (Set.Icc x 1) := by
    apply continuousOn_const.mul
    apply ContinuousOn.sqrt
    exact (continuousOn_const.sub (continuousOn_id' _)).div (continuousOn_id' _)
      (fun y hy => (hx.trans_le hy.1).ne')
  have hd : ∀ y ∈ Set.Ioo x 1, HasDerivAt T (U y) y :=
    fun _ hy => arcsine_deriv ⟨hx.trans hy.1,hy.2⟩
  have hi : IntervalIntegrable U volume x 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx']
    exact intervalIntegral.integrableOn_deriv_of_nonneg hc hd
      (fun _ hy => mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (hx.trans hy.1).le))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx' hc hd hi]
  simp [neg_div]

theorem arcsine_tail {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    (∫⁻ y in Set.Ioc x 1, ENNReal.ofReal y⁻¹ ∂betaMeasure (1/2) (1/2)).toReal =
      2 / Real.pi * Real.sqrt ((1-x)/x) := by
  have hn : 0 ≤ᵐ[(betaMeasure (1/2) (1/2)).restrict (Set.Ioc x 1)] fun y => y⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact inv_nonneg.mpr (hx.trans hy.1).le
  have hm : Measurable D := ENNReal.measurable_ofReal.comp (measurable_betaPDFReal _ _)
  rw [← integral_eq_lintegral_of_nonneg_ae hn (by fun_prop), betaMeasure,
    restrict_withDensity measurableSet_Ioc,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← arcsine_interval hx hx', intervalIntegral.integral_of_le hx']
  rfl

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
