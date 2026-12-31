/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Crossing

/-! # Criterion for a positive atom at one -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

theorem stepSpikeMax_single (x : Mark (0,0,1) → ℝ) : stepSpikeMax (0,0,1) x = 1 := by
  have h (i : Mark (0,0,1)) : i = .inr (.inr 0) := by
    rcases i with i | i | i
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · rw [Subsingleton.elim i (0 : Fin 1)]
  apply top_unique
  refine le_iSup_of_le (Sum.inr (Sum.inr (0 : Fin 1))) ?_
  rw [ite_eq_right (by decide)]
  apply le_iInf
  intro j
  rw [h j]
  simp [arc, balance, Set.projIcc]
  rfl

theorem conditionalLaw_single : (conditionalLaw (0,0,1)).toMeasure = Measure.dirac 1 := by
  have := circle_prob
  have h : stepSpikeMax (0,0,1) = fun _ => 1 := funext stepSpikeMax_single
  unfold conditionalLaw
  erw [ProbabilityMeasure.toMeasure_map, h, Measure.map_const]
  simp

theorem conditional_one_zero (k : Counts) (hk : k.2.2 = 0) :
    (conditionalLaw k).toMeasure {1} = 0 := by
  let μ := fun _ : Mark k => volume.restrict (Set.Ico (0:ℝ) 1)
  have hx : ∀ᵐ x ∂Measure.pi μ, ∀ i, x i ∈ Set.Ico (0:ℝ) 1 :=
    ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae (μ := μ) (i := i)).eventually
      (ae_restrict_mem measurableSet_Ico)
  have hi : ∀ᵐ x ∂Measure.pi μ, ∀ i j, x i = x j → i = j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : i = j
    · exact ae_of_all _ fun _ _ => h
    filter_upwards [no_difference k i j h 0] with x hx he
    exact (hx (sub_eq_zero.mpr he.symm)).elim
  change (Measure.pi μ).map (stepSpikeMax k) {1} = _
  rw [Measure.map_apply (stepSpikeMax_measurable k) (measurableSet_singleton _)]
  rw [← measure_empty (μ := Measure.pi μ)]
  apply measure_congr
  filter_upwards [hx,hi] with x h h'
  exact propext (iff_of_false (spike_free_short k hk x h (fun i j => h' i j)).ne
    (Set.notMem_empty _))

theorem one_atom_iff (a b : ℝ≥0) : 0 < (lawStepSpike a b).toMeasure.real {1} ↔ 0 < b := by
  rw [measureReal_def, ENNReal.toReal_pos_iff, mixture_apply _ _ (measurableSet_singleton _)]
  constructor
  · intro h
    by_contra! hb
    have he : b = 0 := le_antisymm hb bot_le
    subst b
    apply (ne_of_gt h.1)
    refine ENNReal.tsum_eq_zero.mpr fun k => ?_
    by_cases hk : k.2.2 = 0
    · simp [measureReal_def,conditional_one_zero k hk]
    simp [poissonMeasure_real_singleton,hk]
  intro hb
  constructor
  · refine lt_of_lt_of_le ?_ (ENNReal.le_tsum (0,0,1))
    rw [ENNReal.ofReal_pos]
    have h₀ : 0 < (poissonMeasure a).real {0} := by
      rw [poissonMeasure_real_singleton]; positivity
    have h₁ : 0 < (conditionalLaw (0,0,1)).toMeasure.real {1} := by
      rw [conditionalLaw_single]; simp
    exact mul_pos h₁ (mul_pos h₀ (mul_pos h₀ (poissonMeasure_real_singleton_pos 1 hb)))
  · rw [← mixture_apply _ _ (measurableSet_singleton _)]
    exact measure_lt_top _ _

theorem spiked_ne_origin (a b : ℝ≥0) (hb : 0 < b) :
    lawStepSpike a b ≠ ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩ := by
  intro h
  have hp := (one_atom_iff a b).mpr hb
  rw [h] at hp
  change 0 < (Measure.dirac (0 : TimePoint)).real {1} at hp
  simp [measureReal_def] at hp

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
