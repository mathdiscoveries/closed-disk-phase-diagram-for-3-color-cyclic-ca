/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.OddScale

/-! # Local lower estimate for one size-biased deletion -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Real Finset

theorem delete_limit (U : Set TimePoint) (η : ℝ) (k : ℕ)
    (a b w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    {f j : ℕ → ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hf : Tendsto f atTop atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/↑((f i+1)/2:ℕ)) atTop (𝓝 x))
    (q : ℝ≥0∞)
    (h : ∀ K : ℕ, q ≤ liminf (fun i =>
      let L := 2*j i+1
      ENNReal.ofReal (scale (k+1) (f i-L) * pool (k+1) (f i-L)
        (screen U η (max (a i) (w i * ((L:ℝ)-(4*(K:ℝ)+1))))
          (max (b i) (w i * L)) (w i)))) atTop) :
    ENNReal.ofReal (1 * ((√(1-x))^k / (√x * √(1-x))) * coeff 1) * q ≤
    liminf (fun i =>
      let L := 2*j i+1
      (↑((f i+1)/2:ℕ):ℝ≥0∞) * ENNReal.ofReal (scale k (f i) / f i * L *
        ∑ d ∈ bridges (j i), pool (k+1) (f i-L)
          (fun s => screen U η (a i) (b i) (w i) (d::s)))) atTop := by
  have hK := ENNReal.tendsto_ofReal ((catalan_sum.pow 2).div_const 4)
  rw [show (2:ℝ)^2/4 = 1 by norm_num,ENNReal.ofReal_one] at hK
  have hk := ENNReal.Tendsto.mul_const hK
    (b := ENNReal.ofReal (1 * ((√(1-x))^k / (√x * √(1-x))) * coeff 1) * q)
    (Or.inl one_ne_zero)
  rw [one_mul (ENNReal.ofReal _ * q)] at hk
  refine le_of_tendsto hk (Eventually.of_forall fun K => ?_)
  let C := (∑ i ∈ range K, (catalan i:ℝ)/4^i)^2 / 4
  have hc : 0 ≤ C := by unfold C; positivity
  have ht := odd_mesh hf hj
  have hjt := grows (grows hf (by norm_num) (half_mesh hf)) hx.1 hj
  obtain ⟨hlt,hr⟩ := remainder hf hx.2 ht
  have hl := ((((half_mesh hf).mul (odd_ratio hjt)).mul (shape_limit k hx ht hr)).mul
    (total_limit.comp (grows hf hx.1 ht))).const_mul C
  rw [show (1:ℝ)/2*2 = 1 by norm_num] at hl
  rw [← mul_assoc,← ENNReal.ofReal_mul hc,← (ENNReal.tendsto_ofReal hl).liminf_eq]
  refine (mul_le_mul_right (h K) _).trans (ENNReal.le_liminf_mul.trans ?_)
  refine liminf_le_liminf ?_
  filter_upwards [hlt,hjt.eventually (eventually_ge_atTop (3*K))] with i hi hji
  have := total_nonneg 1 (2*j i+1)
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he := odd_scale k (f i) (j i) (f i-(2*j i+1)) ((f i+1)/2) (by omega) (by omega)
  dsimp only at he
  rw [← mul_assoc,mul_assoc C,he]
  have hs := screen_weight U η (a i) (b i) (w i) (hw i) k (f i) (j i) K hji
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (mul_nonneg (div_nonneg (scale_nonneg _ _)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg (2*j i+1)))) (Nat.cast_nonneg ((f i+1)/2)))
  unfold C
  ring

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
