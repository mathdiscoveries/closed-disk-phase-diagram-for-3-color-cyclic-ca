/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BinomialLimit
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BetaMoments

/-! # Normalizing constants for the successive size-biased selections -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Real

/-- Scaling constant for k marked boundaries. -/
def coeff (k : ℕ) : ℝ := (√2)^k * Gamma (((k:ℝ)+1)/2) / (2*√π)

theorem coeff_pos (k : ℕ) : 0 < coeff k := by
  have := Gamma_pos_of_pos (show 0 < ((k:ℝ)+1)/2 by positivity)
  unfold coeff
  positivity

theorem coeff_zero : coeff 0 = 1/2 := by
  simp only [coeff,pow_zero,Nat.cast_zero,zero_add,Gamma_one_half_eq,one_mul]
  field_simp

theorem coeff_one : coeff 1 = √(2/π)/2 := by
  rw [coeff,Nat.cast_one,pow_one,show ((1:ℝ)+1)/2 = 1 by norm_num,Gamma_one,
    sqrt_div (by norm_num)]
  ring

theorem coeff_beta (k : ℕ) :
    coeff 1 * coeff (k+1) * beta (1/2) (((k:ℝ)+1)/2) = coeff k := by
  rw [coeff_one,coeff,coeff,Nat.cast_add,Nat.cast_one,beta,Gamma_one_half_eq,
    show ((k:ℝ)+1+1)/2 = 1/2 + ((k:ℝ)+1)/2 by ring,pow_succ,sqrt_div (by norm_num)]
  have := Gamma_pos_of_pos (show 0 < 1/2 + ((k:ℝ)+1)/2 by positivity)
  field_simp
  exact sq_sqrt (by norm_num)

theorem coeff_next (k : ℕ) : coeff (k+2) = ((k:ℝ)+1) * coeff k := by
  rw [coeff,coeff,pow_add,sq_sqrt (by norm_num),Nat.cast_add,Nat.cast_ofNat,
    show ((k:ℝ)+2+1)/2 = ((k:ℝ)+1)/2 + 1 by ring,Gamma_add_one (by positivity)]
  ring

theorem density_shape (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    coeff 1 * coeff (k+1) * ((√(1-x))^k / (√x * √(1-x))) =
    coeff k * betaPDFReal (1/2) (((k:ℝ)+1)/2) x := by
  have hx' := hx.1
  have hy := sub_pos.mpr hx.2
  rw [betaPDFReal,ite_eq_left (show 0 < x ∧ x < 1 from hx),show (1:ℝ)/2-1 = -(1/2) by ring,
    show ((k:ℝ)+1)/2-1 = (1/2)*k - 1/2 by ring,rpow_neg hx'.le,rpow_sub hy,
    rpow_mul_natCast hy.le,← sqrt_eq_rpow,← sqrt_eq_rpow]
  have := beta_pos (show (0:ℝ)<1/2 by norm_num) (show 0 < ((k:ℝ)+1)/2 by positivity)
  rw [← coeff_beta k]
  field_simp

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
