/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Mixture

/-! # Mass escaping finite sets as the Poisson rate grows -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

theorem poisson_escapes (s : Finset ℕ) :
    Tendsto (fun b : ℝ≥0 => poissonMeasure b (s : Set ℕ)ᶜ) atTop (𝓝 1) := by
  have he (i : ℕ) : Tendsto (fun b : ℝ≥0 => poissonMeasure b {i}) atTop (𝓝 0) := by
    have hc : Tendsto (fun b : ℝ≥0 => (b:ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).comp hc).div_const
      (i.factorial : ℝ)
    simpa only [poissonMeasure_singleton,Function.comp_def,zero_div,ENNReal.ofReal_zero,
      mul_comm] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  have hs : Tendsto (fun b : ℝ≥0 => poissonMeasure b (s : Set ℕ)) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum s (fun i _ => he i))
  simp_rw [prob_compl_eq_one_sub s.measurableSet]
  simpa [Function.comp_def] using (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt.tendsto.comp hs

/-- A lower bound on all sufficiently large counts transfers to the
Poisson mixture, including when the bound is attained only in the limit. -/
theorem poisson_liminf (g : ℕ → ℝ≥0∞) :
    liminf g atTop ≤ liminf (fun b : ℝ≥0 => ∫⁻ q, g q ∂poissonMeasure b) atTop := by
  rw [← forall_lt_iff_le]
  intro d hd
  obtain ⟨c,hdc,hc⟩ := exists_between hd
  apply hdc.trans_le
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hc)
  have ht : Tendsto (fun b : ℝ≥0 =>
      poissonMeasure b (Finset.range N : Set ℕ)ᶜ * c) atTop (𝓝 c) := by
    simpa using ENNReal.Tendsto.mul_const (poisson_escapes (Finset.range N))
      (b := c) (Or.inl one_ne_zero)
  rw [← ht.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun b => ?_)
  calc
    _ = ∫⁻ _ in (Finset.range N : Set ℕ)ᶜ, c ∂poissonMeasure b := by
      rw [setLIntegral_const,mul_comm]
    _ ≤ ∫⁻ q in (Finset.range N : Set ℕ)ᶜ, g q ∂poissonMeasure b := by
      apply setLIntegral_mono' (by measurability)
      intro q hq
      simp at hq
      exact (hN q hq).le
    _ ≤ _ := setLIntegral_le_lintegral _ _

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
