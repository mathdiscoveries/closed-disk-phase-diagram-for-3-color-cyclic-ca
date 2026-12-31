/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PivotMass
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SpikeLimits

/-! # Poisson averaging along the zero-winding diagonal -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem off_diagonal_zero {i j : ℕ} (h : j ≠ i) (q : ℕ) :
    (conditionalLaw (i,j,q)).toMeasure {1} = 0 := by
  let k : Counts := (i,j,q)
  let μ := Measure.pi (fun _ : Mark k => volume.restrict (Set.Ico (0:ℝ) 1))
  change μ.map (stepSpikeMax k) {1} = 0
  rw [Measure.map_apply (stepSpikeMax_measurable k) (measurableSet_singleton _),
    measure_eq_zero_iff_ae_notMem]
  filter_upwards [uniform_locations (Mark k)] with x hx
  exact fun he => h ((full_turn_iff hx.1 hx.2).mp he).1.symm

theorem diagonal_mass (a b : ℝ≥0) :
    (lawStepSpike a b).toMeasure {1} =
      ∑' i : ℕ, ∑' q : ℕ, (conditionalLaw (i,i,q+1)).toMeasure {1} *
        poissonMeasure b {q+1} * poissonMeasure a {i} * poissonMeasure a {i} := by
  rw [mixture_nested a b (measurableSet_singleton _),lintegral_countable']
  refine tsum_congr fun i => ?_
  rw [lintegral_countable',tsum_eq_single i]
  · rw [lintegral_countable',tsum_eq_zero_add' ENNReal.summable,
      conditional_one_zero (i,i,0) rfl,zero_mul,zero_add,
      ← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_right]
  intro j hj
  simp [off_diagonal_zero hj]

theorem diagonal_series (a b : ℝ≥0) :
    (lawStepSpike a b).toMeasure.real {1} =
      Real.exp (-2*a) * ((b:ℝ)*Real.exp (-b)) +
      ∑' k : ℕ, ∑' r : ℕ, ((r:ℝ)+1) * bridgeFactor ((k:ℝ)+1+r) (k+1) 0 *
        (Real.exp (-b) * (b:ℝ)^(r+1) / (r+1).factorial) *
        (Real.exp (-a) * (a:ℝ)^(k+1) / (k+1).factorial) *
        (Real.exp (-a) * (a:ℝ)^(k+1) / (k+1).factorial) := by
  have hn := measure_ne_top (lawStepSpike a b).toMeasure {1}
  rw [diagonal_mass,tsum_eq_zero_add' ENNReal.summable,ENNReal.add_ne_top] at hn
  rw [measureReal_def,diagonal_mass,tsum_eq_zero_add' ENNReal.summable,
    ENNReal.toReal_add hn.1 hn.2]
  congr 1
  · rw [tsum_eq_single 0]
    · rw [show 0+1 = (1:ℕ) by rfl,conditionalLaw_single]
      simp only [ENNReal.toReal_mul,← measureReal_def,poissonMeasure_real_singleton]
      rw [show -2*(a:ℝ) = -a + -(a:ℝ) by ring,Real.exp_add]
      simp
      ring
    intro q hq
    rw [fixed_one_mass]
    simp [bridgeFactor,hq]
  rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hn.2)]
  refine tsum_congr fun k => ?_
  rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top
    (ENNReal.ne_top_of_tsum_ne_top hn.2 k))]
  refine tsum_congr fun r => ?_
  rw [fixed_one_mass]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,← measureReal_def,
    poissonMeasure_real_singleton]
  rw [ENNReal.toReal_ofReal (bridge_nonneg (by positivity) (by positivity) le_rfl)]
  simp only [Nat.cast_add_one]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
