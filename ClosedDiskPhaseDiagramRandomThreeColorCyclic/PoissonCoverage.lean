/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SpikeLimits

/-! # Poisson averaging of the circle coverage coefficients -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem coverage_coefficient (b x : ℝ) (j : ℕ) :
    HasSum (fun n : ℕ => Real.exp (-b) * b^n / n.factorial *
      ((n.choose j : ℝ) * ((-1:ℝ)^j * (1-j*x)^(n-1))))
      ((-1:ℝ)^j * b^j * (1-j*x)^(j-1) / j.factorial * Real.exp (-b*j*x)) := by
  by_cases hj : j = 0
  · subst j
    have he := (NormedSpace.expSeries_div_hasSum_exp b).mul_left (Real.exp (-b))
    simpa [← Real.exp_eq_exp_ℝ,← Real.exp_add,mul_div_assoc] using he
  rw [← hasSum_nat_add_iff' j, Finset.sum_eq_zero (fun i hi => by
    simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]),sub_zero]
  have he := (NormedSpace.expSeries_div_hasSum_exp (b * (1-j*x))).mul_left
    ((-1:ℝ)^j * b^j * (1-j*x)^(j-1) / j.factorial * Real.exp (-b))
  rw [← Real.exp_eq_exp_ℝ,mul_assoc _ (Real.exp (-b)) (Real.exp _),← Real.exp_add,
    show -b + b * (1-j*x) = -b*j*x by ring] at he
  refine he.congr_fun fun n => ?_
  have hc : ((n+j).choose j : ℝ) * n.factorial * j.factorial = (n+j).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n j
  rw [pow_add,show n+j-1 = n+(j-1) by omega, pow_add, mul_pow]
  field_simp
  rw [← hc]
  ring

theorem spike_mixture (b : ℝ≥0) {S : Set TimePoint} (hs : MeasurableSet S) :
    (lawStepSpike 0 b).toMeasure.real S =
      ∑' n : ℕ, Real.exp (-(b:ℝ)) * (b:ℝ)^n / n.factorial *
        (conditionalLaw (0,0,n)).toMeasure.real S := by
  rw [measureReal_def,mixture_nested 0 b hs,zero_poisson,lintegral_dirac,
    lintegral_dirac,lintegral_countable',ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun n => ?_
    rw [ENNReal.toReal_mul, mul_comm, ← measureReal_def, poissonMeasure_real_singleton]
    rfl
  intro n
  exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
