/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Interior
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Weak continuity of the finite two-parameter family -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


/-- The conditional kernel does not change when the Poisson rates vary. -/
theorem mixture_apply (a b : ℝ≥0) {S : Set TimePoint} (hS : MeasurableSet S) :
    (lawStepSpike a b).toMeasure S = ∑' k : Counts, ENNReal.ofReal
      ((conditionalLaw k).toMeasure.real S * ((poissonMeasure a).real {k.1} *
        ((poissonMeasure a).real {k.2.1} * (poissonMeasure b).real {k.2.2}))) := by
  unfold lawStepSpike
  erw [Measure.bind_apply hS (measurable_of_countable _).aemeasurable]
  rw [lintegral_countable']
  refine tsum_congr fun ⟨i,j,k⟩ => ?_
  have hs : ({(i,j,k)} : Set Counts) = {i} ×ˢ ({j} ×ˢ {k}) := by simp
  rw [hs,Measure.prod_prod,Measure.prod_prod]
  simp only [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Finite partial sums suffice for the open-set half of the Portmanteau theorem. -/
theorem finite_continuous : Continuous (fun p : ℝ≥0 × ℝ≥0 => lawStepSpike p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  apply tendsto_of_forall_isOpen_le_liminf'
  intro S hS
  let f := fun (q : ℝ≥0 × ℝ≥0) (k : Counts) => ENNReal.ofReal
    ((conditionalLaw k).toMeasure.real S * ((poissonMeasure q.1).real {k.1} *
      ((poissonMeasure q.1).real {k.2.1} * (poissonMeasure q.2).real {k.2.2})))
  have he (q : ℝ≥0 × ℝ≥0) :
      (lawStepSpike q.1 q.2).toMeasure S = ∑' k, f q k := mixture_apply _ _ hS.measurableSet
  have hf (k : Counts) : Continuous (fun q => f q k) := by
    simp only [f,poissonMeasure_real_singleton]
    refine ENNReal.continuous_ofReal.comp ?_
    fun_prop
  simp only [he]
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have ht : Tendsto (fun q => ∑ k ∈ s, f q k) (𝓝 p) (𝓝 (∑ k ∈ s, f p k)) :=
    (continuous_finsetSum _ (fun k _ => hf k)).tendsto _
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun q => ENNReal.sum_le_tsum s)

/-- The finite-parameter limit on the lower side of the angular seam. -/
theorem spike_zero_limit (a : ℝ≥0) :
    Tendsto (lawStepSpike a) (𝓝[>] 0) (𝓝 (lawStepSpike a 0)) :=
  by
    have h : Continuous (fun b : ℝ≥0 => (a,b)) := continuous_const.prodMk continuous_id
    exact ((finite_continuous.comp h).tendsto 0).mono_left nhdsWithin_le_nhds

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
