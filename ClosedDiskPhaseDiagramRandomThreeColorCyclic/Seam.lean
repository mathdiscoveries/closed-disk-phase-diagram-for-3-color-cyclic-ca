/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SpikeLimits
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Polar

/-! # The joint limit at the angular seam -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

/-- Fatou's lemma with a converging Poisson rate on the outer count. -/
theorem poisson_fatou {a : ℝ≥0} {u : ℕ → ℝ≥0} (hu : Tendsto u atTop (𝓝 a))
    {g : ℕ → ℝ≥0∞} {f : ℕ → ℕ → ℝ≥0∞}
    (hf : ∀ i, g i ≤ liminf (fun n => f n i) atTop) :
    (∫⁻ i, g i ∂poissonMeasure a) ≤
      liminf (fun n => ∫⁻ i, f n i ∂poissonMeasure (u n)) atTop := by
  have ht (i : ℕ) : Tendsto (fun n => poissonMeasure (u n) {i}) atTop (𝓝 (poissonMeasure a {i})) := by
    have hc : Continuous (fun b : ℝ≥0 => poissonMeasure b {i}) := by
      simp only [poissonMeasure_singleton]
      refine ENNReal.continuous_ofReal.comp ?_
      fun_prop
    exact (hc.tendsto _).comp hu
  have he (h : ℕ → ℝ≥0∞) (b : ℝ≥0) :
      (∫⁻ i, h i ∂poissonMeasure b) =
      ∫⁻ i, h i * poissonMeasure b {i} ∂Measure.count := by
    rw [lintegral_count,lintegral_countable']
  simp only [he]
  refine le_trans (lintegral_mono ?_) (lintegral_liminf_le (fun _ => measurable_of_countable _))
  intro i
  exact le_trans (mul_le_mul' (hf i) (ht i).liminf_eq.ge) ENNReal.le_liminf_mul

theorem joint_spike_limit {a : ℝ≥0} {u v : ℕ → ℝ≥0} (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop atTop) :
    Tendsto (fun n => lawStepSpike (u n) (v n)) atTop (𝓝 (lawStepSpike a 0)) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro S hS
  simp only [mixture_nested _ _ hS.measurableSet, zero_poisson, lintegral_dirac]
  refine poisson_fatou hu fun i => poisson_fatou hu fun j => ?_
  have h := (spike_open_limit i j hS).trans
    (poisson_liminf (fun q => (conditionalLaw (i,j,q)).toMeasure S))
  exact h.trans (hv.liminf_le_liminf_comp (u := fun b =>
    ∫⁻ q, (conditionalLaw (i,j,q)).toMeasure S ∂poissonMeasure b))

/-- On the half-open interval of angular coordinates no two turns agree. -/
theorem turn_injective {a b : ℝ≥0} (h : turn a = turn b) : a = b := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_intCast,
    ← mul_assoc, ← Complex.ofReal_mul, ← add_mul, ← Complex.ofReal_add] at hk
  have hi := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hk)
  have eq : (a:ℝ)/(1+a) = (b:ℝ)/(1+b) + k := by
    apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    linarith
  have hb : (b:ℝ)/(1+b) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ha : (a:ℝ)/(1+a) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ha' : 0 ≤ (a:ℝ)/(1+a) := by positivity
  have hb' : 0 ≤ (b:ℝ)/(1+b) := by positivity
  have hl : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by linarith)
  have hr : k < (1:ℤ) := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
  rw [show k = 0 by omega,Int.cast_zero,add_zero] at eq
  apply NNReal.eq
  field_simp at eq
  linarith

/-- Subsequence criterion for gluing the endpoints of the angular parameter. -/
theorem turn_glue {X : Type} [TopologicalSpace X] (F : ℝ≥0 → ℝ≥0 → X)
    (hfin : Continuous (fun p : ℝ≥0 × ℝ≥0 => F p.1 p.2))
    (hinf : ∀ {a : ℝ≥0} {u v : ℕ → ℝ≥0}, Tendsto u atTop (𝓝 a) →
      Tendsto v atTop atTop → Tendsto (fun i => F (u i) (v i)) atTop (𝓝 (F a 0)))
     {a b : ℝ≥0} {u v : ℕ → ℝ≥0} (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto (fun i => turn (v i)) atTop (𝓝 (turn b))) :
    Tendsto (fun n => F (u n) (v n)) atTop (𝓝 (F a b)) := by
  apply tendsto_of_subseq_tendsto
  intro f hf
  have h : Tendsto (fun i => turn ((v ∘ f) i)) atTop (𝓝 (turn b)) := hv.comp hf
  by_cases he : Tendsto (v ∘ f) atTop atTop
  · have ht : turn b = 1 := tendsto_nhds_unique h
      (turn_diverges.comp (NNReal.tendsto_coe_atTop.mpr he))
    have hz : b = 0 := turn_injective (a := b) (b := 0) (ht.trans turn_zero.symm)
    subst b
    exact ⟨id,hinf (hu.comp hf) he⟩
  rw [tendsto_atTop] at he
  simp only [not_forall, not_eventually, not_le] at he
  obtain ⟨d,hd⟩ := he
  have hb : ∃ᶠ i in atTop, (v ∘ f) i ∈ Set.Icc (0:ℝ≥0) d :=
    hd.mono fun i hi => ⟨bot_le,hi.le⟩
  obtain ⟨c,_,g,hg,hc⟩ := isCompact_Icc.tendsto_subseq' hb
  have htc := turn_limit c.coe_nonneg (NNReal.tendsto_coe.mpr hc)
  have heq : c = b := turn_injective (tendsto_nhds_unique htc (h.comp hg.tendsto_atTop))
  subst c
  refine ⟨g,?_⟩
  have hpair : Tendsto (fun i => (u (f (g i)), v (f (g i)))) atTop (𝓝 (a,b)) :=
    (((hu.comp hf).comp hg.tendsto_atTop).prodMk_nhds hc)
  exact (hfin.tendsto (a,b)).comp hpair

theorem turn_law_limit {a b : ℝ≥0} {u v : ℕ → ℝ≥0} (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto (fun i => turn (v i)) atTop (𝓝 (turn b))) :
    Tendsto (fun n => lawStepSpike (u n) (v n)) atTop (𝓝 (lawStepSpike a b)) :=
  turn_glue lawStepSpike finite_continuous joint_spike_limit hu hv

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
