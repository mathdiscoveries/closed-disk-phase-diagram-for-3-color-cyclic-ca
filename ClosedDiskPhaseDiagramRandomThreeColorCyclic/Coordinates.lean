/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Definitions
public import Mathlib.Tactic.Ring

/-! # Cyclic symmetries and radial convergence of the disk coordinate -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

/-- The complex coordinate is unchanged by any cyclic relabeling. -/
theorem rotation_invariance (n : ℕ) (hn : 3 ≤ n) (p q : ColorProbTriple) (r : Fin 3)
    (hr : ∀ a, q.val a = p.val (a+r)) :
    diskInvariant n q = diskInvariant n p := by
  have _ := hn
  have hi : intensity n q = intensity n p := by
    have hi' (v : ColorProbTriple) : intensity n v = n * ∏ a, v.val a := by
      rw [Fin.prod_univ_three, intensity]; ring
    rw [hi', hi']
    simp only [hr]
    exact congrArg ((n : ℝ) * ·) (Equiv.prod_comp (Equiv.addRight r) p.val)
  have hs (a : Fin 3) : spike n q a = spike n p (a+r) := by
    simp only [spike, hr, add_right_comm a (1 : Fin 3) r]
  have hphase : phase n q = phase n p := by
    simp only [phase, hs]
    exact congrArg (fun y : ℝ => Complex.exp (↑(2 * Real.pi * y) * Complex.I))
      (Equiv.sum_comp (Equiv.addRight r) (fun a => spike n p a / (1 + spike n p a)))
  apply Subtype.ext; simp only [diskInvariant, hi, hphase]

theorem intensity_nonnegative (n : ℕ) (p : ColorProbTriple) : 0 ≤ intensity n p :=
  mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (p.property.1 0))
      (p.property.1 1)) (p.property.1 2)

theorem disk_radius (n : ℕ) (p : ColorProbTriple) :
    ‖(diskInvariant n p).val‖ = (1 + intensity n p)⁻¹ := by
  have h := intensity_nonnegative n p
  simp only [diskInvariant, phase, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ 1 + intensity n p by positivity), one_div]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
