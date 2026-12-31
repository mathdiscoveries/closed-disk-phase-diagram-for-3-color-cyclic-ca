/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Alignment
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Radius

/-! # Unrestricted forward convergence at zero intensity -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


/-- The two positive densities determine the expected count of the remaining color. -/
theorem third_count {f : ℕ → ℕ} {p : ℕ → ColorProbTriple} {x y a : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hu : Tendsto (fun i => (p i).val 0) atTop (𝓝 x))
    (hv : Tendsto (fun i => (p i).val 1) atTop (𝓝 y))
    (hi : Tendsto (fun i => intensity (f i) (p i)) atTop (𝓝 a)) :
    Tendsto (fun i => (f i:ℝ)*(p i).val 2) atTop (𝓝 (a/(x*y))) := by
  apply (hi.div (hu.mul hv) (mul_pos hx hy).ne').congr'
  filter_upwards [hu.eventually_ne hx.ne',hv.eventually_ne hy.ne'] with i h h'
  simp only [Pi.div_apply,intensity]
  field_simp

theorem low_limit (b : ℝ≥0) {f : ℕ → ℕ} {p : ℕ → ColorProbTriple} (hf : Tendsto f atTop atTop)
    (hi : Tendsto (fun i => intensity (f i) (p i)) atTop (𝓝 0))
    (hp : Tendsto (fun i => phase (f i) (p i)) atTop (𝓝 (turn b))) :
    Tendsto (fun i => lawScaledTransient (f i) (p i)) atTop (𝓝 (lawStepSpike 0 b)) := by
  refine aligned_limit 0 b ?_ hf hi hp
  intro g q x y hg hx hy hs hu hv hw ha hb
  change Tendsto _ _ (𝓝 (0:ℝ)) at ha
  rcases hy.eq_or_lt with h|h
  · subst y
    rw [add_zero] at hs
    subst x
    exact low_vertex hg hu hv hw ha hb
  have hc := third_count hx h hu hv ha
  rw [zero_div] at hc
  have he := bounded_count_phase hg hx h le_rfl hu hv hc
  rw [mul_zero] at he
  have h0 : b = 0 := turn_injective (tendsto_nhds_unique hb he)
  rw [h0]
  have ht := hc.mul hv
  rw [zero_mul] at ht
  exact quiet_dense hg (p := q) (ht.congr fun i => mul_right_comm _ _ _)
    ((tendsto_natCast_atTop_atTop.comp hg).atTop_mul_pos h hv)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
