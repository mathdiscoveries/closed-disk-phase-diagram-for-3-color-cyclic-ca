/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Polar
public import Mathlib.Tactic.LinearCombination

/-! # Angular limits for the explicit probability triples -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem phase_components (p : ℕ → ColorProbTriple) (b : ℝ) (hb : 0 ≤ b)
    (h₀ : Tendsto (fun n => n * (p n).val 0 ^ 2 * (p n).val 1) atTop atTop)
    (h₁ : Tendsto (fun n => n * (p n).val 1 ^ 2 * (p n).val 2) atTop (𝓝 b))
    (h₂ : Tendsto (fun n => n * (p n).val 2 ^ 2 * (p n).val 0) atTop (𝓝 0))
    (hcut : ∀ᶠ n in atTop, (p n).val 2 ≤ 1/2) :
    Tendsto (fun n => phase n (p n)) atTop (𝓝 (turn b)) := by
  have hA : Tendsto (fun n => turn (spike n (p n) 0)) atTop (𝓝 1) :=
    turn_cutoff (fun n => (p n).val (0+1) ≤ 1/2) (turn_diverges.comp h₀) rfl
  have hB : Tendsto (fun n => turn (spike n (p n) 1)) atTop (𝓝 (turn b)) := by
    apply (turn_limit hb h₁).congr'
    filter_upwards [hcut] with n hn
    unfold spike
    rw [ite_eq_left (show (p n).val (1+1) ≤ 1/2 from hn)]
    rfl
  have hC : Tendsto (fun n => turn (spike n (p n) 2)) atTop (𝓝 1) :=
    turn_cutoff (fun n => (p n).val (2+1) ≤ 1/2) (turn_limit le_rfl h₂) turn_zero
  simpa only [phase_factor, one_mul, mul_one] using (hA.mul hB).mul hC

/-- Cases with a bounded third-color count and two positive limiting densities. -/
theorem phase_dense (p : ℕ → ColorProbTriple) (u q c : ℝ) (hu : 0 < u) (hq : 0 < q)
    (hc : 0 ≤ c) (h : ∀ᶠ n in atTop, (p n).val = ![u, q-c/n, c/n]) :
    Tendsto (fun n => intensity n (p n)) atTop (𝓝 (u*q*c)) ∧
    Tendsto (fun n => phase n (p n)) atTop (𝓝 (turn (q^2*c))) := by
  have hz := tendsto_const_div_atTop_nhds_zero_nat c
  have hv := (tendsto_const_nhds (x := q)).sub hz
  rw [sub_zero] at hv
  constructor
  · apply ((hv.const_mul u).mul_const c).congr'
    filter_upwards [h, eventually_gt_atTop 0] with n he hn
    have hn' : 0 < (n:ℝ) := by positivity
    simp [intensity, he]
    field_simp
  apply phase_components p _ (by positivity)
  · have ht : Tendsto (fun n : ℕ => (n:ℝ) * u^2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    apply (ht.atTop_mul_pos hq hv).congr'
    filter_upwards [h] with n he
    simp [he]
  · apply ((hv.pow 2).mul_const c).congr'
    filter_upwards [h, eventually_gt_atTop 0] with n he hn
    have hn' : 0 < (n:ℝ) := by positivity
    simp [he]
    field_simp
  · have ht := (hz.mul_const c).mul_const u
    rw [zero_mul,zero_mul] at ht
    apply ht.congr'
    filter_upwards [h, eventually_gt_atTop 0] with n he hn
    have hn' : 0 < (n:ℝ) := by positivity
    rw [he]; change c / (n:ℝ) * c * u = n * (c/n)^2 * u
    field_simp
  filter_upwards [h, hz.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n he hn
  rw [he]
  exact hn.le

/-- Two rare colors at the square-root scale. -/
theorem phase_sqrt (p : ℕ → ColorProbTriple) (a : ℝ) (ha : 0 < a)
    (h : ∀ᶠ n in atTop, (p n).val =
      ![1-2*Real.sqrt (a/n), Real.sqrt (a/n), Real.sqrt (a/n)]) :
    Tendsto (fun n => intensity n (p n)) atTop (𝓝 a) ∧
    Tendsto (fun n => phase n (p n)) atTop (𝓝 (turn 0)) := by
  have hv := (tendsto_const_div_atTop_nhds_zero_nat a).sqrt
  rw [Real.sqrt_zero] at hv
  have hu := (tendsto_const_nhds (x := (1:ℝ))).sub (hv.const_mul 2)
  rw [mul_zero, sub_zero] at hu
  have he (n : ℕ) (hn : 0 < n) : n * Real.sqrt (a/n)^2 = a := by
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  constructor
  · have ht := hu.mul_const a
    rw [one_mul] at ht
    apply ht.congr'
    filter_upwards [h, eventually_gt_atTop 0] with n hp hn
    rw [intensity, hp]
    change (1-2*Real.sqrt (a/n))*a = n * (1-2*Real.sqrt (a/n)) * Real.sqrt (a/n) * Real.sqrt (a/n)
    linear_combination -(1 - 2 * Real.sqrt (a/n)) * he n hn
  have hA : Tendsto (fun n => n * (p n).val 0 ^ 2 * (p n).val 1) atTop atTop := by
    have ht : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)*a)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const ha)
    apply (ht.atTop_mul_pos (by norm_num : (0:ℝ) < 1^2) (hu.pow 2)).congr'
    filter_upwards [h, eventually_gt_atTop 0] with n hp hn
    have hsq : Real.sqrt ((n:ℝ)*a) = n * Real.sqrt (a/n) := by
      have hn' : 0 < (n:ℝ) := by positivity
      rw [show (n:ℝ)*a = (n:ℝ)^2*(a/n) by field_simp,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    simp [hp, hsq]
    ring
  have hB : Tendsto (fun n => n * (p n).val 1 ^ 2 * (p n).val 2) atTop (𝓝 0) := by
    have ht := hv.const_mul a
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [h, eventually_gt_atTop 0] with n hp hn
    rw [hp]
    exact congrArg (· * Real.sqrt (a/n)) (he n hn).symm
  have hC : ∀ᶠ n in atTop, (p n).val 2 ≤ 1/2 := by
    filter_upwards [h, hv.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hp hn
    rw [hp]
    exact hn.le
  have hD : Tendsto (fun n => turn (spike n (p n) 2)) atTop (𝓝 1) := by
    apply (tendsto_const_nhds (x := (1:ℂ))).congr'
    filter_upwards [h, hu.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with n hp hn
    have h' : ¬ (p n).val (2+1) ≤ 1/2 := by rw [hp]; exact hn.not_ge
    rw [spike, ite_eq_right h', turn_zero]
  have hE : Tendsto (fun n => turn (spike n (p n) 0)) atTop (𝓝 1) :=
    turn_cutoff (fun n => (p n).val (0+1) ≤ 1/2) (turn_diverges.comp hA) rfl
  have hF : Tendsto (fun n => turn (spike n (p n) 1)) atTop (𝓝 1) :=
    turn_cutoff (fun n => (p n).val (1+1) ≤ 1/2) (turn_limit le_rfl hB) turn_zero
  simpa only [turn_zero,phase_factor,one_mul] using (hE.mul hF).mul hD

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
