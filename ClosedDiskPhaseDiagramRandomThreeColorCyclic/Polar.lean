/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Coordinates
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Inverse coordinates and the phase at the radial endpoints -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem disk_zero_iff (p : ℕ → ColorProbTriple) :
    Tendsto (fun n => diskInvariant n (p n)) atTop (𝓝 0) ↔
      Tendsto (fun n => intensity n (p n)) atTop atTop := by
  rw [tendsto_subtype_rng]
  change Tendsto _ _ (𝓝 (0 : ℂ)) ↔ _
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [disk_radius]
  constructor
  · intro h
    have he : Tendsto (fun n => (1 + intensity n (p n))⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall fun n => inv_pos.mpr
        (add_pos_of_pos_of_nonneg zero_lt_one (intensity_nonnegative n _))⟩
    have hh := tendsto_inv_nhdsGT_zero.comp he
    simp only [Function.comp_def, inv_inv] at hh
    apply tendsto_atTop.2
    intro b
    filter_upwards [hh.eventually (eventually_ge_atTop (1+b))] with i hi
    exact le_of_add_le_add_left hi
  intro h
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n =>
    le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)) h)

/-- One angular factor for a nonnegative, unthresholded spike count. -/
def turn (u : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * (u / (1+u))) * Complex.I)

theorem turn_zero : turn 0 = 1 := by simp [turn]

theorem turn_diverges : Tendsto turn atTop (𝓝 1) := by
  have hi : Tendsto (fun x : ℝ => (1+x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_id)
  have ht : Tendsto (fun x : ℝ => x/(1+x)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1:ℝ)) |>.sub hi
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    field_simp
    ring
  have he := ((ht.const_mul (2*Real.pi)).ofReal.mul_const Complex.I).cexp
  rw [mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I] at he
  exact he

theorem turn_limit {u : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : Tendsto u atTop (𝓝 b)) :
    Tendsto (fun n => turn (u n)) atTop (𝓝 (turn b)) :=
  (((h.div (tendsto_const_nhds.add h) (by positivity)).const_mul (2 * Real.pi)).ofReal.mul_const
    Complex.I).cexp

theorem phase_factor (n : ℕ) (p : ColorProbTriple) :
    phase n p = turn (spike n p 0) * turn (spike n p 1) * turn (spike n p 2) := by
  simp only [phase, Fin.sum_univ_three, turn, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Spike intensities tending to infinity can cross the cutoff arbitrarily often. -/
theorem turn_cutoff {u : ℕ → ℝ} (P : ℕ → Prop) [DecidablePred P] {b : ℂ}
    (h : Tendsto (fun n => turn (u n)) atTop (𝓝 b)) (hb : b = 1) :
    Tendsto (fun n => turn (if P n then u n else 0)) atTop (𝓝 1) := by
  subst b
  apply tendsto_def.2
  intro s hs
  filter_upwards [h hs] with n hn
  change turn (if P n then u n else 0) ∈ s
  split
  · exact hn
  rw [turn_zero]
  exact mem_of_mem_nhds hs

theorem polar_inverse (z : Disk) (hz : z ≠ 0) :
    turn (muOf z) / ↑(1 + (lambdaOf z : ℝ)) = z.val := by
  have hn : 0 < ‖z.val‖ := norm_pos_iff.mpr fun h => hz (Subtype.ext h)
  have hu : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
  let α := z.val.arg / (2*Real.pi)
  have hθ := Int.fract_lt_one α
  have hθ' := Int.fract_nonneg α
  have hμ : (muOf z : ℝ) = Int.fract α / (1 - Int.fract α) :=
    Real.coe_toNNReal _ (div_nonneg hθ' (by linarith))
  have hLam : 1 + (lambdaOf z : ℝ) = ‖z.val‖⁻¹ := by
    rw [lambdaOf, Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr hu) hn.le)]
    field_simp
    ring
  have hratio : (muOf z : ℝ) / (1 + (muOf z : ℝ)) = Int.fract α := by
    apply (div_eq_iff (by positivity : (1:ℝ) + muOf z ≠ 0)).2
    rw [hμ]
    have hpos := sub_pos.mpr hθ
    field_simp
    ring
  have he : 2 * Real.pi * Int.fract α = z.val.arg - ⌊α⌋ * (2 * Real.pi) := by
    rw [Int.fract, mul_sub, show 2*Real.pi*α = z.val.arg from
      mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
    ring
  rw [turn, hratio, he, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_mul, Complex.ofReal_ofNat, sub_mul, mul_assoc (⌊α⌋ : ℂ), Complex.exp_sub,
    Complex.exp_int_mul_two_pi_mul_I, div_one, hLam, Complex.ofReal_inv, div_inv_eq_mul, mul_comm,
    Complex.norm_mul_exp_arg_mul_I]

theorem polar_limit (z : Disk) (hz : z ≠ 0) (p : ℕ → ColorProbTriple)
    (ha : Tendsto (fun n => intensity n (p n)) atTop (𝓝 (lambdaOf z : ℝ)))
    (hb : Tendsto (fun n => phase n (p n)) atTop (𝓝 (turn (muOf z)))) :
    Tendsto (fun n => diskInvariant n (p n)) atTop (𝓝 z) := by
  rw [tendsto_subtype_rng, ← polar_inverse z hz]
  exact hb.div (tendsto_const_nhds.add ha).ofReal (Complex.ofReal_ne_zero.mpr (by positivity))

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
