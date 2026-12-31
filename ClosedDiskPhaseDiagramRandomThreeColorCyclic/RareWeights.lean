/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PaintLimit
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Moments

/-! # Poisson weights along varying ring sizes and densities -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

theorem void_power {f : ℕ → ℕ} {u : ℕ → ℝ} {c : ℝ≥0}
    (hf : Tendsto f atTop atTop) (hu : ∀ᶠ i in atTop, u i ∈ Set.Icc (0:ℝ) 1)
    (hc : Tendsto (fun i => (f i:ℝ) * u i) atTop (𝓝 (c:ℝ))) :
    Tendsto (fun i => (1-u i)^(f i)) atTop (𝓝 (Real.exp (-(c:ℝ)))) := by
  have h₀ : Tendsto (fun i => (1-(c:ℝ)/f i)^(f i)) atTop (𝓝 (Real.exp (-(c:ℝ)))) := by
    simpa only [neg_div,sub_eq_add_neg,Function.comp_def] using
      (Real.tendsto_one_add_div_pow_exp (-(c:ℝ))).comp hf
  have h : Tendsto (fun i => (1-u i)^(f i)) atTop (𝓝 (Real.exp (-(c:ℝ)))) := by
    apply h₀.congr_dist
    have ht : Tendsto (fun i => |(f i:ℝ)*u i - (c:ℝ)|) atTop (𝓝 0) := by
      simpa using (hc.sub_const (c:ℝ)).abs
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht
    have hn : Tendsto (fun i => (f i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hf
    filter_upwards [hu,hn.eventually (eventually_gt_atTop (c:ℝ))] with i huᵢ hi
    have hp := lt_of_le_of_lt c.coe_nonneg hi
    have hv := div_le_one hp |>.mpr hi.le
    rw [Real.dist_eq]
    refine (abs_pow_sub_pow_le ..).trans ?_
    have he : |1 - (c:ℝ)/f i - (1-u i)| * (f i:ℝ) = |(f i:ℝ)*u i - (c:ℝ)| := by
      conv_lhs => rhs; rw [← abs_of_pos hp]
      rw [← abs_mul]
      congr 1
      field_simp
      ring
    rw [he]
    apply mul_le_of_le_one_right (abs_nonneg _)
    apply pow_le_one₀ (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr hv),abs_of_nonneg (sub_nonneg.mpr huᵢ.2)]
    exact max_le (sub_le_self _ (by positivity)) (sub_le_self _ huᵢ.1)
  exact h

/-- Section 6.3 of the earlier written proof (sources/proof.md)
needs the weight limit even when the mean count varies.
A difference of powers bounds the error by the change of the mean. -/
theorem varying_weight {f : ℕ → ℕ} {u : ℕ → ℝ} {c : ℝ≥0}
    (hf : Tendsto f atTop atTop) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1)
    (hc : Tendsto (fun i => (f i:ℝ) * u i) atTop (𝓝 (c:ℝ))) (m : ℕ) :
    Tendsto (fun i => ENNReal.ofReal ((1-u i)^(f i) * ((f i:ℝ)*u i)^m / m.factorial))
      atTop (𝓝 ((poissonMeasure c) {m})) := by
  have h := void_power hf (.of_forall hu) hc
  rw [poissonMeasure_singleton]
  exact ENNReal.tendsto_ofReal ((h.mul (hc.pow m)).div_const _)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
