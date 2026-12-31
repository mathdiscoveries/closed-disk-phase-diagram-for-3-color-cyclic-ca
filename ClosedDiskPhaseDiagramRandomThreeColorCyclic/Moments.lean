/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Definitions

/-! # Centering the lifted color differences -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


/-- Signed color difference for an open path of independent colors. -/
def deltaColor (a b : Fin 3) : ℝ := if b = a then 0 else if b = a+1 then 1 else -1

/-- Mean increment given the current color. -/
def drift (p : ColorProbTriple) (a : Fin 3) : ℝ := p.val (a+1) - p.val (a+2)

/-- Centered increment in the martingale decomposition of the lift. -/
def fluctuation (p : ColorProbTriple) (a b : Fin 3) : ℝ :=
  deltaColor a b + drift p b - drift p a

/-- Predictable variance of the next centered increment. -/
def localVariance (p : ColorProbTriple) (a : Fin 3) : ℝ :=
  9 * p.val (a+1) * p.val (a+2) * (1-p.val a)

variable (p : ColorProbTriple)

theorem triple_sum : p.val 0 + p.val 1 + p.val 2 = 1 := by
  simpa [Fin.sum_univ_succ,add_assoc] using p.property.2

theorem color_le (a : Fin 3) : p.val a ≤ 1 :=
  (Finset.single_le_sum (f := p.val) (fun i _ => p.property.1 i)
    (Finset.mem_univ a)).trans_eq p.property.2

theorem drift_formula (a : Fin 3) :
    ∑ b, p.val b * deltaColor a b = drift p a ∧ |drift p a| ≤ 1 ∧
      ∑ b, p.val b * drift p b = 0 := by
  refine ⟨?_,abs_le.mpr ⟨?_,?_⟩,?_⟩
  · fin_cases a <;> norm_num [Fin.sum_univ_succ,deltaColor,drift] <;> ring
  · unfold drift; linarith [p.property.1 (a+1),color_le p (a+2)]
  · unfold drift; linarith [p.property.1 (a+2),color_le p (a+1)]
  · norm_num [Fin.sum_univ_succ,drift]; ring

/-- The third color has index minus the sum of the two observed indices. -/
theorem fluctuation_formula (a b : Fin 3) :
    fluctuation p a b = 3 * deltaColor a b * p.val (-(a+b)) := by
  have h := triple_sum p
  fin_cases a <;> fin_cases b <;>
    norm_num [fluctuation,drift,deltaColor,show -(1:Fin 3) = 2 by decide,show -(2:Fin 3) = 1 by decide] <;> linarith

theorem fluctuation_bound (a b : Fin 3) : |fluctuation p a b| ≤ 3 := by
  rw [fluctuation_formula,abs_mul]
  have hp := p.property.1 (-(a+b))
  rw [abs_of_nonneg hp]
  have := color_le p (-(a+b))
  rw [neg_add_rev] at this
  unfold deltaColor
  split_ifs <;> norm_num <;> linarith

/-- The row sums for conditioning on the observed color. -/
theorem row_moments (a : Fin 3) :
    ∑ b, p.val b * fluctuation p a b = 0 ∧
    ∑ b, p.val b * (fluctuation p a b)^2 = localVariance p a := by
  have h := triple_sum p
  constructor
  · fin_cases a <;> norm_num [Fin.sum_univ_succ,fluctuation_formula,deltaColor,
      show -(1:Fin 3) = 2 by decide,show -(2:Fin 3) = 1 by decide] <;> ring!
  · have h0 : 1-p.val 0 = p.val 1 + p.val 2 := by linarith
    have h1 : 1-p.val 1 = p.val 0 + p.val 2 := by linarith
    have h2 : 1-p.val 2 = p.val 0 + p.val 1 := by linarith
    fin_cases a <;> norm_num [Fin.sum_univ_succ,fluctuation_formula,deltaColor,
      show -(1:Fin 3) = 2 by decide,show -(2:Fin 3) = 1 by decide,
      localVariance,h0,h1,h2] <;> ring!

/-- The variance normalization and the second moment used in the weak law. -/
theorem variance_moments :
    ∑ a, p.val a * localVariance p a = 18 * p.val 0 * p.val 1 * p.val 2 ∧
    ∑ a, p.val a * (localVariance p a)^2 ≤ 27 * p.val 0 * p.val 1 * p.val 2 := by
  have h := triple_sum p
  have hp (a) := p.property.1 a
  constructor
  · norm_num [Fin.sum_univ_succ,localVariance]
    linear_combination -9 * p.val 0 * p.val 1 * p.val 2 * h
  · have hv (a) : p.val a * (localVariance p a)^2 ≤
        81*p.val a * (p.val (a+1))^2 * (p.val (a+2))^2 := by
      have hl := hp a
      have hu := color_le p a
      have he : (1-p.val a)^2 ≤ 1 := by nlinarith
      unfold localVariance
      calc
        _ = (81*p.val a * (p.val (a+1))^2 * (p.val (a+2))^2) * (1-p.val a)^2 := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) he
    apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun a _ => hv a)
    have hs : 3*(p.val 0*p.val 1+p.val 1*p.val 2+p.val 2*p.val 0) ≤ 1 := by
      nlinarith [sq_nonneg (p.val 0-p.val 1),sq_nonneg (p.val 1-p.val 2),
        sq_nonneg (p.val 2-p.val 0),congrArg (fun x : ℝ => x^2) h]
    have hh := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 27*p.val 0*p.val 1*p.val 2 by
        have := hp 0; have := hp 1; have := hp 2; positivity)
    norm_num [Fin.sum_univ_succ]
    linarith

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
