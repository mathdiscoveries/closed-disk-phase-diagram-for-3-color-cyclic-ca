/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.IntegralSeries
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.AtomSeries

/-! # Exact masses and interior continuity for all finite intensities -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem atom_coefficient (a b : ℝ) (k r : ℕ) :
    ((r:ℝ)+1) * bridgeFactor ((k:ℝ)+1+r) (k+1) 0 *
        (Real.exp (-b) * b^(r+1) / (r+1).factorial) *
        (Real.exp (-a) * a^(k+1) / (k+1).factorial) *
        (Real.exp (-a) * a^(k+1) / (k+1).factorial) =
    Real.exp (-2*a) * (a*b * (a * (a^2)^k / ((k.factorial:ℝ)*(k+1).factorial) *
      (Real.exp (-b) * b^r / r.factorial * (1 / ((k:ℝ)+r+1) / (k+r+1+1))))) := by
  rw [bridgeFactor,ite_eq_right (by positivity),show -2*a = -a + -a by ring,Real.exp_add,
    Nat.factorial_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul,Nat.cast_add_one,
    Nat.cast_add_one,pow_succ,pow_succ,← pow_mul,mul_comm 2 k,pow_mul,
    show (k:ℝ)+1+r = k+r+1 by ring]
  field_simp
  ring

theorem one_atom_formula (a b : ℝ≥0) :
    (lawStepSpike a b).toMeasure.real {1} = Real.exp (-2*a) *
      ((b:ℝ) * Real.exp (-b) + (a:ℝ)*b *
      ∫ x in (0 : ℝ)..1, x * Real.exp (-(b:ℝ)*x) * besselRatio a x) := by
  rw [diagonal_series,bessel_moment a b b.coe_nonneg,mul_add,← tsum_mul_left,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  rw [exponential_moment b b.coe_nonneg,← tsum_mul_left,← tsum_mul_left,← tsum_mul_left]
  exact tsum_congr fun r => atom_coefficient a b k r


/-- The paper's theorem "Dual atoms and interior continuity".
All atoms of a finite-parameter law and their exact masses. -/
theorem finite_atoms (a b : ℝ≥0) :
    let P := (lawStepSpike a b).toMeasure
    let l : ℝ := a
    let m : ℝ := b
    (∀ x : ℝ, x ≠ 0 → x ≠ 1 → P {t | t.val = x} = 0) ∧
    ContinuousOn (fun x : ℝ => P.real {t | t.val ≤ x}) (Set.Ioo 0 1) ∧
    P.real {0} = Real.exp (-m) * (2 * Real.exp (-l) - Real.exp (-2*l)) ∧
    0 < P.real {0} ∧
    P.real {1} = Real.exp (-2*l) * (m * Real.exp (-m) + l*m *
      ∫ x in (0 : ℝ)..1, x * Real.exp (-m*x) * besselRatio l x) ∧
    (0 < P.real {1} ↔ 0 < b) :=
  ⟨finite_no_other_atoms a b, finite_cdf a b, zero_atom a b, zero_atom_pos a b,
    one_atom_formula a b, one_atom_iff a b⟩

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
