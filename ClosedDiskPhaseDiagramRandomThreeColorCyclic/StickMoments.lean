/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BetaMoments
public import Mathlib.Probability.Independence.Integration

/-! # Summing the power moments of the stick fragments -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

local notation "B" => (fun j : ℕ => betaMeasure (1/2) (((j:ℝ)+1)/2))
local notation "Q" => Measure.infinitePi B
local notation "R" => (fun (n : ℕ) (v : ℕ → ℝ) => ∏ i ∈ Finset.range n, (1 - v i))
local notation "F" => (fun (n : ℕ) (v : ℕ → ℝ) => v n * R n v)
attribute [local instance] beta_prob

theorem residue_bounds {v : ℕ → ℝ} (hv : ∀ i, v i ∈ Set.Ioo (0:ℝ) 1) (j : ℕ) :
    R j v ∈ Set.Ioc (0:ℝ) 1 := by
  exact ⟨Finset.prod_pos fun i _ => sub_pos.mpr (hv i).2,
    Finset.prod_le_one₀ (fun i _ => (sub_pos.mpr (hv i).2).le)
      (fun i _ => sub_le_self _ (hv i).1.le)⟩

theorem fragment_bounds {v : ℕ → ℝ} (hv : ∀ i, v i ∈ Set.Ioo (0:ℝ) 1) (j : ℕ) :
    F j v ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := residue_bounds hv j
  exact ⟨mul_pos (hv j).1 ha,
    (mul_le_of_le_one_right (hv j).1.le hb).trans_lt (hv j).2⟩

theorem residue_integrable (j r : ℕ) : Integrable (fun v => (R j v)^r) Q := by
  apply Integrable.of_bound (by apply Measurable.aestronglyMeasurable; fun_prop) 1
  filter_upwards [stick_open] with v hv
  obtain ⟨ha,hb⟩ := residue_bounds hv j
  rw [Real.norm_of_nonneg (pow_nonneg ha.le _)]
  exact pow_le_one₀ ha.le hb

theorem fragment_integrable (j r : ℕ) : Integrable (fun v => (F j v)^r) Q := by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards [stick_open] with v hv
  obtain ⟨ha,hb⟩ := fragment_bounds hv j
  rw [Real.norm_of_nonneg (pow_nonneg ha.le _)]
  exact pow_le_one₀ ha.le hb.le

theorem break_factor (j r : ℕ) (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ v, (R j v)^r * g (v j) ∂Q) =
      (∫ v, (R j v)^r ∂Q) * ∫ x, g x ∂B j := by
  let X := fun i : ℕ => fun v : ℕ → ℝ => 1 - v i
  have hm (i) : Measurable (X i) := by unfold X; fun_prop
  have hi : iIndepFun X Q := iIndepFun_infinitePi (P := B)
    (X := fun _ x => 1 - x) (by fun_prop)
  have h := (hi.indepFun_prod_range_succ hm j).comp (φ := fun x => x^r)
    (ψ := fun x => g (1-x)) (by fun_prop) (by fun_prop)
  have he : IndepFun (fun v => (R j v)^r) (fun v => g (v j)) Q := by
    simpa only [Function.comp_def, X, Finset.prod_fn, sub_sub_cancel] using h
  dsimp only
  rw [← Measure.infinitePi_map_eval B j, integral_map (measurable_pi_apply j).aemeasurable
    hg.aestronglyMeasurable]
  exact he.integral_mul_eq_mul_integral (residue_integrable j r).aestronglyMeasurable ((hg.comp (measurable_pi_apply j)).aestronglyMeasurable)

theorem residue_step (j r : ℕ) :
    (∫ v, (R (j+1) v)^r ∂Q) =
      (∫ v, (R j v)^r ∂Q) * ∫ x, (1-x)^r ∂B j := by
  simpa only [Finset.prod_range_succ, mul_pow] using
    break_factor j r (fun x => (1-x)^r) (by fun_prop)

theorem fragment_step (j r : ℕ) :
    (∫ v, (F j v)^r ∂Q) =
      (∫ v, (R j v)^r ∂Q) * ∫ x, x^r ∂B j := by
  rw [← break_factor j r (fun x => x^r) (by fun_prop)]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by dsimp only; rw [mul_pow, mul_comm]

theorem residue_mean (n : ℕ) :
    (∫ v, (R n v)^1 ∂Q) = 1/((n:ℝ)+1) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.prod_empty, one_pow, integral_const, probReal_univ, one_smul, Nat.cast_zero, zero_add, div_one]
  | succ n ih =>
    rw [residue_step, ih, beta_residue]
    push_cast
    field_simp
    ring

theorem fragment_telescope (n r : ℕ) :
    (∑ j ∈ Finset.range n, ∫ v, (F j v)^(r+1) ∂Q) +
      (∫ v, (R n v)^(r+1) ∂Q) * (∫ x, x^r ∂B n) = ∫ x, x^r ∂B 0 := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.prod_empty, one_pow, integral_const, probReal_univ, one_smul, Finset.sum_empty, zero_add, one_mul]
  | succ n ih =>
    rw [← ih, Finset.sum_range_succ, residue_step, fragment_step, beta_rec n r]
    ring

theorem fragment_nonneg (j r : ℕ) : 0 ≤ ∫ v, (F j v)^r ∂Q := by
  apply integral_nonneg_of_ae
  filter_upwards [stick_open] with v hv
  exact pow_nonneg (fragment_bounds hv j).1.le _

/-- The residual moment vanishes even for the zeroth moment of the size-biased law. -/
theorem fragment_moments (r : ℕ) :
    HasSum (fun j => ∫ v, (F j v)^(r+1) ∂Q) (∫ x, x^r ∂B 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => fragment_nonneg j _)]
  have h (n : ℕ) : (∫ v, (R n v)^(r+1) ∂Q) * (∫ x, x^r ∂B n) ∈
      Set.Icc 0 (1/((n:ℝ)+1)) := by
    have hn : 0 ≤ ∫ v, (R n v)^(r+1) ∂Q := by
      apply integral_nonneg_of_ae
      filter_upwards [stick_open] with v hv
      exact pow_nonneg (residue_bounds hv n).1.le _
    constructor
    · apply mul_nonneg hn
      apply integral_nonneg_of_ae
      filter_upwards [beta_open n] with x hx
      exact pow_nonneg hx.1.le _
    · apply le_trans (mul_le_of_le_one_right hn _)
      · rw [← residue_mean]
        apply integral_mono_ae (residue_integrable _ _) (residue_integrable _ _)
        filter_upwards [stick_open] with v hv
        exact pow_le_pow_of_le_one (residue_bounds hv n).1.le (residue_bounds hv n).2
          (Nat.succ_pos r)
      · have hc : (∫ _ : ℝ, (1:ℝ) ∂B n) = 1 := by rw [integral_const, probReal_univ, one_smul]
        apply le_trans _ hc.le
        apply integral_mono_ae (beta_pow_integrable n r) (integrable_const _)
        filter_upwards [beta_open n] with x hx
        exact pow_le_one₀ hx.1.le hx.2.le
  have ht := squeeze_zero (fun n => (h n).1) (fun n => (h n).2)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hu := (tendsto_const_nhds (x := ∫ x, x^r ∂B 0)).sub ht
  rw [sub_zero] at hu
  refine hu.congr fun n => ?_
  exact (sub_eq_of_eq_add (fragment_telescope n r).symm)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
