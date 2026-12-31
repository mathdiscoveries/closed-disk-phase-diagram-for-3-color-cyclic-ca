/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BetaGrid

/-! # Lower bounds for unrestricted factorial counts -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Real Finset

attribute [local instance] beta_prob

theorem total_lower (k : ℕ) {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    ENNReal.ofReal (coeff (k+1)) ≤
    liminf (fun i => ENNReal.ofReal (total (k+1) (f i))) atTop := by
  induction k generalizing f with
  | zero => exact (ENNReal.tendsto_ofReal (total_limit.comp hf)).liminf_eq.ge
  | succ k ih =>
    let N := fun i => f i+1
    have hN : Tendsto N atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_succ _) hf
    have he : Tendsto (fun i => (N i:ℝ)/f i) atTop (𝓝 1) := by
      have ht := (tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp hf)
      rw [add_zero] at ht
      refine ht.congr' ?_
      filter_upwards [hf.eventually (eventually_gt_atTop 0)] with i hi
      simp only [N,Nat.cast_add,Nat.cast_one,Function.comp_apply,add_div,div_self (by positivity : (f i:ℝ) ≠ 0)]
    let A := fun i j => ENNReal.ofReal (scale (k+2) (f i) * ((k:ℝ)+1) *
      (pool 1 j (fun _ => True) * pool (k+1) (f i-j) (fun _ => True)))
    have ha (i) : ∑ j ∈ range (N i), A i j = ENNReal.ofReal (total (k+2) (f i)) := by
      unfold A total N
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
        mul_nonneg (mul_nonneg (scale_nonneg _ _) (by positivity))
          (mul_nonneg (pool_nonneg _ _ _) (pool_nonneg _ _ _))),
        ← mul_sum,total_split,← mul_assoc,← sum_range_reflect]
      congr 2
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [show f i+1-1-j = f i-j by omega, Nat.sub_sub_self (by omega : j ≤ f i),mul_comm]
    change ENNReal.ofReal (coeff (k+2)) ≤ liminf (fun i => ENNReal.ofReal (total (k+2) (f i))) atTop
    simp_rw [← ha]
    rw [coeff_next]
    suffices ENNReal.ofReal (((k:ℝ)+1)*coeff k) *
        (∫⁻ _x, (1:ℝ≥0∞) ∂betaMeasure (1/2) (((k:ℝ)+1)/2)) ≤
        liminf (fun i => ∑ j ∈ range (N i), A i j) atTop by simpa only [lintegral_const,measure_univ,mul_one] using this
    refine grid_beta k _ (by positivity) N hN A _ measurable_const ?_
    intro x hx j hj
    have ht : Tendsto (fun i => (j i:ℝ)/f i) atTop (𝓝 x) := by
      have h := hj.mul he
      rw [mul_one] at h
      refine h.congr' (Eventually.of_forall fun i => ?_)
      have : 0 < N i := Nat.succ_pos _
      field_simp
    obtain ⟨hlt,hr⟩ := remainder hf hx.2 ht
    have hjt := grows hf hx.1 ht
    have hrt := grows hf (sub_pos.mpr hx.2) hr
    have hl := ((he.mul (shape_limit k hx ht hr)).const_mul ((k:ℝ)+1)).mul
      (total_limit.comp hjt)
    rw [one_mul] at hl
    rw [mul_one,← (ENNReal.tendsto_ofReal hl).liminf_eq]
    refine (mul_le_mul_right (ih hrt) _).trans (ENNReal.le_liminf_mul.trans ?_)
    refine liminf_le_liminf ?_
    filter_upwards [hlt,hjt.eventually (eventually_gt_atTop 0)] with i h1 h2
    have h3 : 0 < f i-j i := by omega
    have h4 : 0 < f i := by omega
    have := total_nonneg 1 (j i)
    simp only [Pi.mul_apply,Function.comp_apply,A]
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    unfold total
    have hs := shape_scale k (f i) (j i) (f i-j i) h2 h3 (by omega)
    calc
      _ = ((k:ℝ)+1) * ((N i:ℝ)/f i) *
        (((√(↑(f i-j i:ℕ)/(f i:ℝ)))^k / (√((j i:ℝ)/f i) * √(↑(f i-j i:ℕ)/(f i:ℝ)))) *
          scale 1 (j i) * scale (k+1) (f i-j i)) *
        (pool 1 (j i) (fun _ => True) * pool (k+1) (f i-j i) (fun _ => True)) := by ring
      _ = _ := by rw [hs]; field_simp

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
