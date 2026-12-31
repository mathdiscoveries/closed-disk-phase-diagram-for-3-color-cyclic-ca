/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Conditioning
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Order.Interval.Finset.Fin

/-! # Predictable variation in the large-winding regime -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


variable {n : ℕ} (p : ColorProbTriple)

/-- Normalized sum of the conditional variances over a deterministic
selection of coordinates. The last coordinate is available for closing
the independent path. -/
def variationSum (s : Finset (Fin (n+1))) (x : Fin (n+1) → Fin 3) : ℝ :=
  (∑ i ∈ s, localVariance p (x i)) / (18 * intensity n p)

theorem variation_mean (s : Finset (Fin (n+1))) (h : 0 < intensity n p) :
    ∫ x, variationSum p s x ∂(iidColors (n+1) p).toMeasure = (s.card:ℝ)/n := by
  have hn : (n:ℝ) ≠ 0 := by
    intro he
    simp [intensity,he] at h
  unfold variationSum
  rw [integral_div,integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp_rw [color_integral p _ (localVariance p),(variance_moments p).1]
  rw [Finset.sum_const,nsmul_eq_mul, div_eq_div_iff (by positivity) hn]
  unfold intensity
  ring

/-- The second moment estimate yields the rate in Proposition 3.2
of the earlier written proof (sources/proof.md). -/
theorem variation_bound (s : Finset (Fin (n+1))) (hs : s.card ≤ n) (h : 0 < intensity n p) :
    variance (variationSum p s) (iidColors (n+1) p).toMeasure ≤ 1 / (12 * intensity n p) := by
  let μ := (iidColors (n+1) p).toMeasure
  let ν := (PMF.ofFintype (fun i => ENNReal.ofReal (p.val i)) (color_sum p)).toMeasure
  let X := fun i : Fin (n+1) => fun x : Fin (n+1) → Fin 3 => localVariance p (x i)
  have hi : iIndepFun X μ :=
    iIndepFun_pi (μ := fun _ : Fin (n+1) => ν) (X := fun _ => localVariance p)
      (fun _ => (measurable_of_finite _).aemeasurable)
  have hm (i) : MemLp (X i) 2 μ :=
    (memLp_two_iff_integrable_sq (.of_discrete)).mpr Integrable.of_finite
  have hb (i) : variance (X i) μ ≤ 27 * p.val 0 * p.val 1 * p.val 2 := by
    apply (variance_le_expectation_sq (hm i).aestronglyMeasurable).trans
    exact (color_integral p i (fun a => (localVariance p a)^2)).trans_le
      (variance_moments p).2
  have hv : variance (∑ i ∈ s, X i) μ ≤ 27 * intensity n p := by
    rw [IndepFun.variance_sum (fun i _ => hm i) (fun _ _ _ _ hij => hi.indepFun hij)]
    apply (Finset.sum_le_sum fun i _ => hb i).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    have hp := p.property.1 0
    have hq := p.property.1 1
    have hr := p.property.1 2
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity))
    unfold intensity
    exact le_of_eq (by ring)
  have he : variationSum p s = fun x => (∑ i ∈ s, X i) x * (18 * intensity n p)⁻¹ := by
    ext x
    simp only [variationSum,Finset.sum_apply,X,div_eq_mul_inv]
  rw [he,variance_mul_const]
  apply le_trans (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
  exact le_of_eq (by field_simp; ring)

/-- Quantitative concentration before passing to an invariance principle. -/
theorem variation_deviation (s : Finset (Fin (n+1))) (hs : s.card ≤ n)
    (h : 0 < intensity n p) (ε : ℝ) (he : 0 < ε) :
    (iidColors (n+1) p).toMeasure {x | ε ≤ |variationSum p s x - (s.card:ℝ)/n|} ≤
      ENNReal.ofReal ((1 / (12 * intensity n p)) / ε^2) := by
  rw [← variation_mean p s h]
  have hm : MemLp (variationSum p s) 2 (iidColors (n+1) p).toMeasure :=
    (memLp_two_iff_integrable_sq (.of_discrete)).mpr Integrable.of_finite
  exact (meas_ge_le_variance_div_sq hm he).trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (variation_bound p s hs h) (sq_nonneg _)))

theorem variation_concentration (q : ℕ → ColorProbTriple)
    (s : ∀ k : ℕ, Finset (Fin (k+1))) (hs : ∀ k, (s k).card ≤ k)
    (h : Tendsto (fun k => intensity k (q k)) atTop atTop) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun k => (iidColors (k+1) (q k)).toMeasure
      {x | ε ≤ |variationSum (q k) (s k) x - ((s k).card:ℝ)/k|}) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (h.const_mul_atTop (by norm_num : (0:ℝ) < 12))
  have hu := ENNReal.tendsto_ofReal (ht.div_const (ε^2))
  simp only [zero_div,ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with k hk
  exact variation_deviation _ _ (hs k) hk _ he

theorem time_index (t : TimePoint) (k : ℕ) : ⌊t.val * k⌋₊ < k+1 := by
  have he : t.val * k ≤ k := mul_le_of_le_one_left (by positivity) t.property.2
  exact Nat.lt_succ_of_le (Nat.floor_le_of_le he)

/-- Pointwise convergence in probability of the normalized predictable
variation, including times zero and one. -/
theorem variation_at_time (q : ℕ → ColorProbTriple)
    (h : Tendsto (fun k => intensity k (q k)) atTop atTop)
    (t : TimePoint) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun k => (iidColors (k+1) (q k)).toMeasure
      {x | ε ≤ |variationSum (q k) (Finset.Iio ⟨_,time_index t k⟩) x - t.val|})
      atTop (𝓝 0) := by
  let s := fun k : ℕ => Finset.Iio (⟨_,time_index t k⟩ : Fin (k+1))
  have hs (k) : (s k).card = ⌊t.val * k⌋₊ := Fin.card_Iio _
  have hm (k) : (s k).card ≤ k := by rw [hs]; exact Nat.le_of_lt_succ (time_index t k)
  have ha : Tendsto (fun k : ℕ => ((s k).card:ℝ)/k) atTop (𝓝 t.val) := by
    simp only [hs]
    exact (tendsto_nat_floor_mul_div_atTop t.property.1).comp tendsto_natCast_atTop_atTop
  have hh := half_pos he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (variation_concentration q s hm h (ε/2) hh) (Eventually.of_forall fun _ => bot_le)
  filter_upwards [ha.eventually (Metric.ball_mem_nhds _ hh)] with k hk
  rw [Real.dist_eq] at hk
  refine measure_mono fun x hx => ?_
  change ε ≤ |variationSum (q k) (s k) x - t.val| at hx
  change ε/2 ≤ |variationSum (q k) (s k) x - ((s k).card:ℝ)/k|
  linarith [abs_sub_le (variationSum (q k) (s k) x) (((s k).card:ℝ)/k) t.val]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
