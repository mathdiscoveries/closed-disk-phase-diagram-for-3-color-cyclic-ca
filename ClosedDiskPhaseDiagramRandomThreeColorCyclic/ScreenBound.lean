/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SuccessLimit

/-! # Approximation of open events by a single positive error margin -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Real Finset

local notation "B" => (fun j : ℕ => betaMeasure (1/2) (((j:ℝ)+1)/2))
local notation "Q" => Measure.infinitePi B
attribute [local instance] beta_prob

theorem success_lower {U : Set TimePoint} (hU : IsOpen U) :
    lawLInfty.toMeasure U ≤ liminf (fun n : ℕ =>
      Q {v | success U (1/((n:ℝ)+1)) 0 n 0 1 v}) atTop := by
  let E := fun n : ℕ => {v | success U (1/((n:ℝ)+1)) 0 n 0 1 v}
  have hm (n) : MeasurableSet (E n) :=
    success_meas _ _ _ _ measurable_const measurable_const measurable_id
  let g := fun n => (E n).indicator (fun _ => (1:ℝ≥0∞))
  have hg (n) : Measurable (g n) := measurable_const.indicator (hm n)
  change (Q).map largestPiece U ≤ _
  rw [Measure.map_apply largestPiece_measurable hU.measurableSet,
    ← lintegral_indicator_one (hU.measurableSet.preimage largestPiece_measurable)]
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le hg).trans (liminf_le_liminf ?_))
  · filter_upwards [success_eventual U hU] with v hv
    by_cases h : v ∈ largestPiece ⁻¹' U
    · rw [Set.indicator_of_mem h]
      refine le_liminf_of_le (h := ?_)
      filter_upwards [hv h] with n hn
      exact le_of_eq (Set.indicator_of_mem (show v ∈ E n from hn) _).symm
    rw [Set.indicator_of_notMem h]
    exact bot_le
  filter_upwards with n
  exact (lintegral_indicator_one (hm n)).le

theorem screen_lower {U : Set TimePoint} (hU : IsOpen U) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < lawLInfty.toMeasure.real U) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in atTop,
      r ≤ 2 * (scale 0 m * pool 0 m (screen U η 0 0 (1/m))) := by
  have he : ENNReal.ofReal r < lawLInfty.toMeasure U := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top lawLInfty.toMeasure U)]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr |>.mpr hr'
  obtain ⟨n,hn,he'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (eventually_lt_of_lt_liminf (he.trans_le (success_lower hU)))).exists
  let η := 1/((n:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  have hw : Tendsto (fun i : ℕ => (1/(i:ℝ)) * i) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    field_simp
  have h := selection U hη 0 n (by omega) (fun i => by positivity) tendsto_id
    (tendsto_const_nhds (x := (0:ℝ))) (tendsto_const_nhds (x := (0:ℝ))) hw
  have hl := (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (coeff_pos 0)).ne'
    ENNReal.ofReal_ne_top) he'
  rw [← ENNReal.ofReal_mul (coeff_pos 0).le,coeff_zero] at hl
  rw [coeff_zero] at h
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_lt_of_lt_liminf (hl.trans_le h)] with m hm
  have hh := lt_of_not_ge fun hh => hm.not_ge (ENNReal.ofReal_le_ofReal hh)
  simp only [id_eq] at hh
  linarith

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
