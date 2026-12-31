/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.FixedDensity
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # A summable majorant for averaging the one-sided density -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical



/-- Probability of the specified ordered triple of counts. -/
def countMass (a b : ℝ≥0) (k : Counts) : ℝ :=
  (poissonMeasure a).real {k.1} *
    ((poissonMeasure a).real {k.2.1} * (poissonMeasure b).real {k.2.2})

theorem countMass_nonneg (a b : ℝ≥0) (k : Counts) : 0 ≤ countMass a b k := by
  unfold countMass
  exact mul_nonneg measureReal_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)

theorem count_series (a b : ℝ≥0) {S : Set TimePoint} (hs : MeasurableSet S) :
    HasSum (fun k => (conditionalLaw k).toMeasure.real S * countMass a b k)
      ((lawStepSpike a b).toMeasure.real S) := by
  have ht := measure_ne_top (lawStepSpike a b).toMeasure S
  rw [mixture_apply a b hs] at ht
  have h := ENNReal.summable_toReal ht
  rw [measureReal_def,mixture_apply a b hs,ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top ht)]
  convert! h.hasSum using 1
  ext k
  exact (ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (countMass_nonneg a b k))).symm

theorem poisson_exponential (a : ℝ≥0) :
    Summable (fun n : ℕ => (4:ℝ)^n * (poissonMeasure a).real {n}) := by
  refine ((Real.summable_pow_div_factorial (4*a)).mul_left (Real.exp (-a))).congr fun n => ?_
  rw [poissonMeasure_real_singleton,mul_pow]
  ring

theorem count_second (a b : ℝ≥0) :
    Summable (fun k : Counts => ((k.1:ℝ)+k.2.1+k.2.2)^2 * countMass a b k) := by
  have hp (a : ℝ≥0) : 0 ≤ (fun n : ℕ => (4:ℝ)^n * (poissonMeasure a).real {n}) :=
    fun _ => mul_nonneg (by positivity) measureReal_nonneg
  have h := (poisson_exponential a).mul_of_nonneg
    ((poisson_exponential a).mul_of_nonneg (poisson_exponential b) (hp a) (hp b)) (hp a)
      (fun _ => mul_nonneg (hp a _) (hp b _))
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (countMass_nonneg a b k))
    (fun k => ?_) h
  have hn : (((k.1:ℝ)+k.2.1+k.2.2)) ≤ 2^(k.1+k.2.1+k.2.2) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k.1+k.2.1+k.2.2)).le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn 2)
    (countMass_nonneg a b k)).trans_eq ?_
  rw [← pow_mul,mul_comm _ (2:ℕ),pow_mul,show (2:ℝ)^2 = 4 by norm_num,pow_add,pow_add]
  unfold countMass
  ring

theorem average_density (a b : ℝ≥0) (g : Counts → ℝ)
    (hg : ∀ k, Tendsto (fun ε => (conditionalLaw k).toMeasure.real ({t : TimePoint | 1-ε < t.val ∧ t.val < 1}) / ε)
      (𝓝[>] (0:ℝ)) (𝓝 (g k))) :
    Tendsto (fun ε => (lawStepSpike a b).toMeasure.real ({t : TimePoint | 1-ε < t.val ∧ t.val < 1}) / ε)
      (𝓝[>] (0:ℝ)) (𝓝 (∑' k, g k * countMass a b k)) := by
  let f := fun (ε : ℝ) k => (conditionalLaw k).toMeasure.real ({t : TimePoint | 1-ε < t.val ∧ t.val < 1}) / ε * countMass a b k
  have ht (k) : Tendsto (fun ε => f ε k) (𝓝[>] (0:ℝ)) (𝓝 (g k * countMass a b k)) :=
    (hg k).mul_const _
  refine (tendsto_tsum_of_dominated_convergence (f := f) (g := fun k => g k * countMass a b k)
    (count_second a b) ht ?_).congr ?_
  · filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with ε he hu
    intro k
    have h : 0 < ε := he
    rw [Real.norm_of_nonneg (show 0 ≤ f ε k from mul_nonneg
      (div_nonneg measureReal_nonneg h.le) (countMass_nonneg a b k))]
    exact mul_le_mul_of_nonneg_right (fixed_density_bound k h hu) (countMass_nonneg a b k)
  intro ε
  rw [← (count_series a b (near_measurable ε)).tsum_eq,← tsum_div_const]
  exact tsum_congr fun k => by unfold f; ring

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
