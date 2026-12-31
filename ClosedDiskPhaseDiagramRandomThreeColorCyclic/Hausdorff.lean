/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Definitions
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Determination of probability measures on the unit interval by power moments -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem polynomial_integrals {P Q : Measure TimePoint} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : ∀ i : ℕ, (∫ x, x.val^i ∂P) = ∫ x, x.val^i ∂Q)
    (p : Polynomial ℝ) :
    (∫ x, p.eval x.val ∂P) = ∫ x, p.eval x.val ∂Q := by
  have hi (M : Measure TimePoint) [IsProbabilityMeasure M] (i : ℕ) :
      Integrable (fun x : TimePoint => p.coeff i * x.val^i) M :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ (fun i _ => hi P i), integral_finsetSum _ (fun i _ => hi Q i)]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, integral_const_mul, h i]

theorem time_moments_unique {P Q : Measure TimePoint} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : ∀ i : ℕ, (∫ x, x.val^i ∂P) = ∫ x, x.val^i ∂Q) :
    P = Q := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 f.toContinuousMap
    (ε/2) (half_pos hε)
  rw [ContinuousMap.norm_lt_iff _ (half_pos hε)] at hp
  have hu (M : Measure TimePoint) [IsProbabilityMeasure M] :
      dist (∫ x, p.eval x.val ∂M) (∫ x, f x ∂M) ≤ ε/2 := by
    rw [dist_eq_norm, ← integral_sub
      (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)) (f.integrable M)]
    have hb : ∀ᵐ x ∂M, ‖p.eval x.val - f x‖ ≤ ε/2 := ae_of_all _ fun x => (hp x).le
    simpa using norm_integral_le_of_norm_le_const hb
  apply le_trans (dist_triangle _ (∫ x, p.eval x.val ∂P) _)
  rw [dist_comm _ (∫ x, p.eval x.val ∂P)]
  exact (add_le_add (hu P) (by rw [polynomial_integrals h p]; exact hu Q)).trans
    (add_halves ε).le

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
