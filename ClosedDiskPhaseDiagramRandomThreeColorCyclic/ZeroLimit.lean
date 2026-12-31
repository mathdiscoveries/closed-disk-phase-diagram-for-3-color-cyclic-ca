/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ValleyMass
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BoundaryLimit

/-! # Characterization of convergence to the point mass at zero -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem intensity_of_zero (p : ℕ → ColorProbTriple)
    (hl : Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 (lawStepSpike 0 0))) :
    Tendsto (fun n => intensity n (p n)) atTop (𝓝 0) := by
  let E := {t : TimePoint | 1/20 ≤ t.val}
  have hc : IsClosed E := isClosed_le continuous_const continuous_subtype_val
  have he : (lawStepSpike 0 0).toMeasure E = 0 := by
    rw [law_origin]
    change Measure.dirac (0 : TimePoint) E = 0
    rw [Measure.dirac_apply' _ hc.measurableSet,Set.indicator_of_notMem]
    norm_num [E]
  have hf := measure_mono_null hc.frontier_subset he
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hl hf
  rw [he] at ht
  have ht' := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).comp ht
  rw [ENNReal.toReal_zero] at ht'
  apply tendsto_order.mpr
  refine ⟨fun d hd => Eventually.of_forall fun i =>
    hd.trans_le (intensity_nonnegative i _),?_⟩
  intro d hd
  have h : 0 < 1 - Real.exp (-(d/240)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hp : 0 < ((1/3)^8 * (1 - Real.exp (-(d/240))) / 8)^5 := by positivity
  filter_upwards [eventually_ge_atTop 120,ht'.eventually (gt_mem_nhds hp)] with n hn hlt
  exact lt_of_not_ge fun hi => (valley_mass hn (p n) hd hi).not_gt hlt

/-- The paper's corollary "Zero-winding criterion".
Both the radial and angular conditions for convergence to zero,
with the minimum-count sufficient condition on the zero-intensity boundary. -/
theorem zero_winding_iff (p : ℕ → ColorProbTriple) :
    let δ : Law := ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
    lawStepSpike 0 0 = δ ∧
    (Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 δ) ↔
      Tendsto (fun n => intensity n (p n)) atTop (𝓝 0) ∧
      Tendsto (fun n => phase n (p n)) atTop (𝓝 1)) ∧
    (Tendsto (fun n => intensity n (p n)) atTop (𝓝 0) →
      Tendsto (fun n => minCount n (p n)) atTop atTop →
      Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 δ)) := by
  dsimp only
  refine ⟨law_origin,?_,?_⟩
  · rw [← law_origin]
    constructor
    · intro h
      have hi := intensity_of_zero p h
      exact ⟨hi,by simpa only [NNReal.coe_zero,turn_zero] using (boundary_iff p 0 hi).mp h⟩
    rintro ⟨hi,hp⟩
    exact (boundary_iff p 0 hi).mpr (by simpa only [NNReal.coe_zero,turn_zero] using hp)
  rw [← law_origin]
  exact minimum_zero p

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
