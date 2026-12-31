/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PoolScale

/-! # Passing from the deletion mesh to the beta kernel -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Real Finset

theorem grows {f j : ℕ → ℕ} {x : ℝ} (hf : Tendsto f atTop atTop)
    (hx : 0 < x) (ht : Tendsto (fun i => (j i:ℝ)/f i) atTop (𝓝 x)) :
    Tendsto j atTop atTop := by
  have h : Tendsto (fun i => (j i:ℝ)) atTop atTop := by
    refine (ht.pos_mul_atTop hx (tendsto_natCast_atTop_atTop.comp hf)).congr' ?_
    filter_upwards [hf.eventually (eventually_gt_atTop 0)] with i hi
    simp only [Function.comp_apply,div_mul_cancel₀ _ (by positivity : (f i:ℝ) ≠ 0)]
  exact tendsto_atTop.2 fun n => (h.eventually (eventually_ge_atTop (n:ℝ))).mono
    fun i hi => by exact_mod_cast hi

theorem remainder {f j : ℕ → ℕ} {x : ℝ} (hf : Tendsto f atTop atTop)
    (hx : x < 1) (ht : Tendsto (fun i => (j i:ℝ)/f i) atTop (𝓝 x)) :
    (∀ᶠ i in atTop, j i < f i) ∧
    Tendsto (fun i => (↑(f i-j i:ℕ):ℝ)/f i) atTop (𝓝 (1-x)) := by
  have he : ∀ᶠ i in atTop, j i < f i := by
    filter_upwards [ht.eventually (gt_mem_nhds hx),hf.eventually (eventually_gt_atTop 0)] with i h h'
    exact_mod_cast (div_lt_one (by positivity : 0 < (f i:ℝ))).mp h
  refine ⟨he,((tendsto_const_nhds (x := (1:ℝ))).sub ht).congr' ?_⟩
  filter_upwards [he] with i hi
  have : 0 < f i := by omega
  rw [Nat.cast_sub hi.le,sub_div,div_self (by positivity)]

theorem grid_beta (k : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (A : ℕ → ℕ → ℝ≥0∞)
    (q : ℝ → ℝ≥0∞) (hq : Measurable q)
    (h : ∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ j : ℕ → ℕ,
      Tendsto (fun i => (j i:ℝ)/N i) atTop (𝓝 x) →
      ENNReal.ofReal (c * ((√(1-x))^k / (√x * √(1-x))) * coeff 1) *
        (ENNReal.ofReal (coeff (k+1)) * q x) ≤
      liminf (fun i => (N i:ℝ≥0∞) * A i (j i)) atTop) :
    ENNReal.ofReal (c * coeff k) *
      (∫⁻ x, q x ∂betaMeasure (1/2) (((k:ℝ)+1)/2)) ≤
      liminf (fun i => ∑ j ∈ range (N i), A i j) atTop := by
  have mb (a b : ℝ) : Measurable (betaPDF a b) :=
    ENNReal.measurable_ofReal.comp (measurable_betaPDFReal a b)
  unfold betaMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (mb _ _) hq,
    ← lintegral_const_mul _ ((mb _ _).mul hq)]
  apply grid_fatou N hN
  · intro x hx
    simp [betaPDF,betaPDFReal, show ¬ (0 < x ∧ x < 1) from hx]
  intro x hx j hj
  refine le_trans ?_ (h x hx j hj)
  have h1 := coeff_pos 1
  have hk := coeff_pos k
  have hp := hx.1
  have hy := sub_pos.mpr hx.2
  rw [Pi.mul_apply,← mul_assoc,← mul_assoc,betaPDF,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),mul_assoc c (coeff k),← density_shape k hx]
  exact le_of_eq (by congr 2; ring)

theorem shape_limit (k : ℕ) {f j : ℕ → ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (ht : Tendsto (fun i => (j i:ℝ)/f i) atTop (𝓝 x))
    (hr : Tendsto (fun i => (↑(f i-j i:ℕ):ℝ)/f i) atTop (𝓝 (1-x))) :
    Tendsto (fun i => (√(↑(f i-j i:ℕ)/(f i:ℝ)))^k /
      (√((j i:ℝ)/f i) * √(↑(f i-j i:ℕ)/(f i:ℝ)))) atTop
      (𝓝 ((√(1-x))^k / (√x * √(1-x)))) := by
  have hp := hx.1
  have hy := sub_pos.mpr hx.2
  exact (hr.sqrt.pow k).div (ht.sqrt.mul hr.sqrt) (by positivity)

theorem shape_scale (k n j r : ℕ) (hj : 0 < j) (hr : 0 < r) (he : j+r=n) :
    ((√((r:ℝ)/n))^k / (√((j:ℝ)/n) * √((r:ℝ)/n))) * scale 1 j * scale (k+1) r =
    (n:ℝ) * scale (k+2) n := by
  have hn : 0 < n := by omega
  unfold scale
  rw [sqrt_div (by positivity),sqrt_div (by positivity),div_pow,pow_one,pow_succ,
    pow_add (√(n:ℝ)),show (2:ℝ)^n = 2^j * 2^r by rw [← he,pow_add]]
  field_simp
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul, sq_sqrt (by positivity : (0:ℝ) ≤ j),sq_sqrt (by positivity : (0:ℝ) ≤ r),
    sq_sqrt (by positivity : (0:ℝ) ≤ n)]
  ring

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
