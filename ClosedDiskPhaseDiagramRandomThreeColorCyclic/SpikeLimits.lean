/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PoissonTail
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SpikeConvergence

/-! # Gluing the two ends of the spike parameter -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

theorem mixture_nested (a b : ℝ≥0) {S : Set TimePoint} (hS : MeasurableSet S) :
    (lawStepSpike a b).toMeasure S =
    ∫⁻ i, ∫⁻ j, ∫⁻ q, (conditionalLaw (i,j,q)).toMeasure S ∂poissonMeasure b
      ∂poissonMeasure a ∂poissonMeasure a := by
  unfold lawStepSpike
  erw [Measure.bind_apply hS (measurable_of_countable _).aemeasurable]
  rw [lintegral_prod _ (measurable_of_countable _).aemeasurable]
  exact lintegral_congr fun _ => lintegral_prod _ (measurable_of_countable _).aemeasurable

/-- The paper's proposition "Seam gluing across spike limits".
Both ends of the spike parameter give the spike-free law. -/
theorem spike_limits (a : ℝ≥0) :
    Tendsto (lawStepSpike a) (𝓝[>] 0) (𝓝 (lawStepSpike a 0)) ∧
    Tendsto (lawStepSpike a) atTop (𝓝 (lawStepSpike a 0)) := by
  refine ⟨spike_zero_limit a, tendsto_of_forall_isOpen_le_liminf' ?_⟩
  intro S hS
  simp only [mixture_nested _ _ hS.measurableSet, zero_poisson, lintegral_dirac]
  refine le_trans (lintegral_mono ?_) (lintegral_liminf_le (fun _ => measurable_of_countable _))
  intro i
  refine le_trans (lintegral_mono ?_) (lintegral_liminf_le (fun _ => measurable_of_countable _))
  intro j
  exact (spike_open_limit i j hS).trans
    (poisson_liminf (fun q => (conditionalLaw (i,j,q)).toMeasure S))

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
