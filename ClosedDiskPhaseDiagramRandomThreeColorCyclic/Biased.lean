/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.StickMoments
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Hausdorff

/-! # Size-biased sampling of the fragments -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

local notation "B" => (fun j : ℕ => betaMeasure (1/2) (((j:ℝ)+1)/2))
local notation "Q" => Measure.infinitePi B
local notation "R" => (fun (n : ℕ) (v : ℕ → ℝ) => ∏ i ∈ Finset.range n, (1 - v i))
local notation "F" => (fun (n : ℕ) (v : ℕ → ℝ) => v n * R n v)
attribute [local instance] beta_prob
local notation "clip" => Set.projIcc (0:ℝ) 1 time_order
local notation "W" => Measure.sum (fun j : ℕ =>
  Measure.map (fun v => clip (F j v)) (Measure.withDensity Q (fun v => ENNReal.ofReal (F j v))))

/-- Integration against the sum of the fragment laws weighted by their lengths. -/
theorem biased_integral (g : TimePoint → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g x ∂W = ∑' j, ∫⁻ v, ENNReal.ofReal (F j v) * g (clip (F j v)) ∂Q := by
  rw [lintegral_sum_measure]
  refine tsum_congr fun j => ?_
  have hm : Measurable (F j) := by fun_prop
  have hc : Measurable (fun v => clip (F j v)) := continuous_projIcc.measurable.comp hm
  rw [lintegral_map hg hc]
  exact lintegral_withDensity_eq_lintegral_mul Q (ENNReal.measurable_ofReal.comp hm) (hg.comp hc)

theorem biased_moment (r : ℕ) :
    ∫⁻ t, ENNReal.ofReal (t.val^r) ∂W = ENNReal.ofReal (∫ x, x^r ∂B 0) := by
  rw [biased_integral (fun t => ENNReal.ofReal (t.val^r)) (by fun_prop), ← (fragment_moments r).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun j => fragment_nonneg j _) (fragment_moments r).summable]
  refine tsum_congr fun j => ?_
  have h : 0 ≤ᵐ[Q] fun v => (F j v)^(r+1) := by
    filter_upwards [stick_open] with v hv
    exact pow_nonneg (fragment_bounds hv j).1.le _
  rw [ofReal_integral_eq_lintegral_ofReal (fragment_integrable _ _) h]
  apply lintegral_congr_ae
  filter_upwards [stick_open] with v hv
  obtain ⟨ha,hb⟩ := fragment_bounds hv j
  have hc : clip (F j v) = ⟨F j v, ha.le, hb.le⟩ := Set.projIcc_of_mem _ _
  change ENNReal.ofReal (F j v) * ENNReal.ofReal ((clip (F j v)).val^r) =
    ENNReal.ofReal ((F j v)^(r+1))
  rw [hc, pow_succ', ENNReal.ofReal_mul ha.le]

theorem biased_probability : IsProbabilityMeasure W := by
  have h := biased_moment 0
  simp only [pow_zero, ENNReal.ofReal_one, lintegral_const, one_mul,
    integral_const, probReal_univ, one_smul] at h
  exact ⟨h⟩

/-- A length-biased pick from the entire partition has the same law as the first break. -/
theorem biased_law : W = Measure.map clip (B 0) := by
  have := biased_probability
  have hm : Measurable clip := continuous_projIcc.measurable
  have : IsProbabilityMeasure (Measure.map clip (B 0)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply time_moments_unique
  intro r
  have hi : Integrable (fun t : TimePoint => t.val^r) W :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hn : 0 ≤ᵐ[W] fun t : TimePoint => t.val^r :=
    ae_of_all _ fun t => pow_nonneg t.property.1 _
  have h₀ : 0 ≤ ∫ x, x^r ∂B 0 := by
    apply integral_nonneg_of_ae
    filter_upwards [beta_open 0] with x hx
    exact pow_nonneg hx.1.le _
  rw [integral_map hm.aemeasurable (by fun_prop)]
  rw [← ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),
    ofReal_integral_eq_lintegral_ofReal hi hn, biased_moment, ENNReal.toReal_ofReal h₀]
  apply integral_congr_ae
  filter_upwards [beta_open 0] with x hx
  have hc : clip x = ⟨x, hx.1.le, hx.2.le⟩ := Set.projIcc_of_mem _ _
  rw [hc]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
