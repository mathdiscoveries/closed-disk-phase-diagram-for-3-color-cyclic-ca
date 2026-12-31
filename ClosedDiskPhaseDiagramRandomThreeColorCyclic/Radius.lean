/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Punctured

/-! # Inverting the coordinates on the punctured disk -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

/-- This applies both to an individual finite ring and to the limiting parametrization. -/
theorem read_polar {z : Disk} {a : ℝ} {v : ℂ} (ha : 0 ≤ a) (hv : ‖v‖ = 1)
    (he : z.val = v / ↑(1+a)) :
    z ≠ 0 ∧ (lambdaOf z : ℝ) = a ∧ turn (muOf z) = v := by
  have hr : ‖z.val‖ = (1+a)⁻¹ := by
    rw [he,norm_div,hv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),one_div]
  have hz : z ≠ 0 := by
    intro h
    have hzero : z.val = 0 := congrArg Subtype.val h
    rw [hzero,norm_zero] at hr
    exact (by positivity : (0:ℝ) < (1+a)⁻¹).ne hr
  have hl : (lambdaOf z : ℝ) = a := by
    have heq : (1-(1+a)⁻¹)/(1+a)⁻¹ = a := by field_simp; ring
    rw [lambdaOf,hr,heq,Real.coe_toNNReal a ha]
  refine ⟨hz,hl,?_⟩
  have ht := polar_inverse z hz
  rw [hl,he] at ht
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr (by positivity))).mp ht

theorem disk_point (a b : ℝ≥0) :
    ∃ z : Disk, z ≠ 0 ∧ lambdaOf z = a ∧ muOf z = b ∧ ‖z.val‖ = (1+(a:ℝ))⁻¹ := by
  have hv : ‖turn b‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hr : ‖turn b / (↑(1+(a:ℝ)) : ℂ)‖ = (1+(a:ℝ))⁻¹ := by
    rw [norm_div,hv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),one_div]
  have hb : turn b / (↑(1+(a:ℝ)) : ℂ) ∈ Metric.closedBall (0:ℂ) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,hr]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right a.coe_nonneg)
  obtain ⟨hz,hl,ht⟩ := read_polar (z := ⟨_,hb⟩) a.coe_nonneg hv rfl
  exact ⟨_,hz,NNReal.eq hl,turn_injective ht,hr⟩

theorem polar_iff (z : Disk) (hz : z ≠ 0) (p : ℕ → ColorProbTriple) :
    Tendsto (fun n => diskInvariant n (p n)) atTop (𝓝 z) ↔
      Tendsto (fun n => intensity n (p n)) atTop (𝓝 (lambdaOf z : ℝ)) ∧
      Tendsto (fun n => phase n (p n)) atTop (𝓝 (turn (muOf z))) := by
  refine ⟨fun h => ?_,fun h => polar_limit z hz p h.1 h.2⟩
  have he (n) := read_polar (z := diskInvariant n (p n)) (intensity_nonnegative n (p n))
    (show ‖phase n (p n)‖ = 1 from Complex.norm_exp_ofReal_mul_I _) rfl
  exact ⟨(NNReal.tendsto_coe.mpr ((lambda_continuous hz).tendsto.comp h)).congr
    (fun n => (he n).2.1), ((turn_continuous hz).tendsto.comp h).congr (fun n => (he n).2.2)⟩

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
