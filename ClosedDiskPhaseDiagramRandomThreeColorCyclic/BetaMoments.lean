/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Stick
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Moments of successive independent beta breaks -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


local notation "B" => (fun j : ℕ => betaMeasure (1/2) (((j:ℝ)+1)/2))
attribute [local instance] beta_prob

theorem beta_open (j : ℕ) : ∀ᵐ x ∂B j, x ∈ Set.Ioo (0:ℝ) 1 := by
  change ∀ᵐ x ∂betaMeasure _ _, _
  unfold betaMeasure
  have mb (a b : ℝ) : Measurable (betaPDF a b) :=
    ENNReal.measurable_ofReal.comp (measurable_betaPDFReal a b)
  rw [ae_withDensity_iff (mb _ _)]
  exact ae_of_all _ fun t ht =>
    ⟨lt_of_not_ge fun h => ht (betaPDF_eq_zero_of_nonpos h),
      lt_of_not_ge fun h => ht (betaPDF_eq_zero_of_one_le h)⟩

theorem beta_pow_integrable (j r : ℕ) : Integrable (fun x => x^r) (B j) := by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards [beta_open j] with x hx
  rw [Real.norm_of_nonneg (pow_nonneg hx.1.le _)]
  exact pow_le_one₀ hx.1.le hx.2.le

theorem mixed_moment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r s : ℕ) :
    ∫ x, x^r * (1-x)^s ∂betaMeasure a b = beta (a+r) (b+s) / beta a b := by
  have ha' : 0 < a+r := by positivity
  have hb' : 0 < b+s := by positivity
  have := isProbabilityMeasureBeta ha' hb'
  have h (c : ℝ) : c = ∫ _ : ℝ, c ∂betaMeasure (a+r) (b+s) := by simp
  rw [h (beta _ _ / _)]
  have mb (u w : ℝ) : Measurable (betaPDF u w) :=
    ENNReal.measurable_ofReal.comp (measurable_betaPDFReal u w)
  unfold betaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (mb _ _)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (mb _ _)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, betaPDF]
  by_cases hx : 0 < x ∧ x < 1
  · rw [ENNReal.toReal_ofReal (betaPDFReal_pos hx.1 hx.2 ha hb).le,
      ENNReal.toReal_ofReal (betaPDFReal_pos hx.1 hx.2 ha' hb').le]
    simp only [betaPDFReal, ite_eq_left hx]
    rw [show a+r-1 = a-1+r by ring, show b+s-1 = b-1+s by ring,
      Real.rpow_add hx.1, Real.rpow_add (sub_pos.mpr hx.2),
      Real.rpow_natCast, Real.rpow_natCast]
    have := beta_pos ha' hb'
    field_simp
  · simp [betaPDFReal, hx]

/-- The shape update is what permits the sum over all remaining breaks to telescope. -/
theorem beta_shift (b : ℝ) (hb : 0 < b) (r : ℕ) :
    beta (1/2+r) (b+1) =
    beta (1/2) (b+(r+1)) * (beta (1/2+r) (1/2+b) / beta (1/2) (1/2+b)) := by
  unfold beta
  rw [show (1:ℝ)/2+(1/2+b) = b+1 by ring,
    show (1:ℝ)/2+r+(1/2+b) = b+(r+1) by ring,
    show (1:ℝ)/2+(b+(r+1)) = 1/2+r+(b+1) by ring]
  have h₁ := Real.Gamma_pos_of_pos (show (0:ℝ) < 1/2 by norm_num)
  have h₂ := Real.Gamma_pos_of_pos (show (0:ℝ) < 1/2+b by positivity)
  have h₃ := Real.Gamma_pos_of_pos (show (0:ℝ) < b+((r:ℝ)+1) by positivity)
  have h₄ := Real.Gamma_pos_of_pos (show (0:ℝ) < b+1 by positivity)
  field_simp

theorem beta_rec (j r : ℕ) :
    (∫ x, x^r ∂B j) = (∫ x, x^(r+1) ∂B j) +
    (∫ x, (1-x)^(r+1) ∂B j) * (∫ x, x^r ∂B (j+1)) := by
  have hb : 0 < ((j:ℝ)+1)/2 := by positivity
  have ha : (0:ℝ) < 1/2 := by norm_num
  rw [← sub_eq_iff_eq_add', ← integral_sub (beta_pow_integrable j r)
    (beta_pow_integrable j (r+1))]
  simp only [show ∀ x : ℝ, x^r - x^(r+1) = x^r * (1-x)^1 from fun x => by ring]
  have h₁ := mixed_moment ha hb 0 (r+1)
  have h₂ := mixed_moment ha (add_pos ha hb) r 0
  simp only [Nat.cast_zero, add_zero, pow_zero, one_mul, mul_one,
    Nat.cast_add, Nat.cast_one] at h₁ h₂
  rw [mixed_moment ha hb, h₁, show ((↑(j+1:ℕ) : ℝ)+1)/2 = 1/2+((j:ℝ)+1)/2 by
        push_cast; ring, h₂, Nat.cast_one, beta_shift _ hb]
  ring

theorem beta_residue (j : ℕ) :
    (∫ x, (1-x)^1 ∂B j) = ((j:ℝ)+1)/(j+2) := by
  have hb : 0 < ((j:ℝ)+1)/2 := by positivity
  have ha : (0:ℝ) < 1/2 := by norm_num
  have h := mixed_moment ha hb 0 1
  simp only [Nat.cast_zero, Nat.cast_one, add_zero, pow_zero, one_mul] at h
  dsimp only
  rw [h]
  unfold beta
  rw [← add_assoc, Real.Gamma_add_one hb.ne', Real.Gamma_add_one (add_pos ha hb).ne']
  have h₁ := Real.Gamma_pos_of_pos ha
  have h₂ := Real.Gamma_pos_of_pos hb
  have h₃ := Real.Gamma_pos_of_pos (add_pos ha hb)
  field_simp
  ring

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
