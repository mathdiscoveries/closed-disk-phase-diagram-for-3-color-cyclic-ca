/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Bessel
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Monotonicity of the Bessel contribution to the endpoint density -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem square_control (r : ℝ) (hr : 0 ≤ r) (y : ℝ) (hy : |y| ≤ r) (k : ℕ) :
    ‖(y^k / (k.factorial : ℝ))^2‖ ≤ (r^2)^k / k.factorial := by
  have hk : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),div_pow,show (y^k)^2 = (y^2)^k by rw [← pow_mul,← pow_mul,Nat.mul_comm],sq (k.factorial:ℝ),
    ← div_div]
  refine (div_le_self (by positivity) hk).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq.mpr (by rwa [abs_of_nonneg hr])) _

theorem bessel_product_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * besselOne (2*y))
      (2*x * ∑' k : ℕ, (x^k / (k.factorial:ℝ))^2) x := by
  let g := fun (k : ℕ) (y : ℝ) => y^(2*k+1+1) / ((k.factorial:ℝ) * (k+1).factorial)
  let d := fun (k : ℕ) (y : ℝ) => 2*y * (y^k / (k.factorial:ℝ))^2
  have he (y : ℝ) : y * besselOne (2*y) = ∑' k, g k y := by
    rw [besselOne,← tsum_mul_left]
    apply tsum_congr
    intro k
    unfold g
    rw [show 2*y/2 = y by ring,pow_succ _ (2*k+1),← mul_div_assoc,mul_comm y]
  have hd (k : ℕ) (y : ℝ) : HasDerivAt (g k) (d k y) y := by
    convert (hasDerivAt_pow (2*k+1+1) y).div_const
      ((k.factorial:ℝ) * (k+1).factorial) using 1
    simp only [d,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat,
      Nat.factorial_succ,Nat.cast_succ,pow_succ _ (2*k),pow_mul]
    field_simp
    ring
  let r := |x| + 1
  have hr : 0 ≤ r := by unfold r; positivity
  have hx : x ∈ Set.Ioo (-r) r := abs_lt.mp (by unfold r; linarith)
  have hb (k : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (-r) r) :
      ‖d k y‖ ≤ 2*r * ((r^2)^k / (k.factorial:ℝ)) := by
    have h := (abs_lt.mpr hy).le
    unfold d; rw [norm_mul]
    exact mul_le_mul (by rw [norm_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2),
      Real.norm_eq_abs]; gcongr) (square_control _ hr _ h _) (norm_nonneg _) (by positivity)
  have hz : Summable fun k => g k x := by
    have h := (bessel_extension.1 (2*x)).summable.mul_left x
    simp only [show 2*x/2 = x by ring] at h
    refine h.congr fun k => ?_
    unfold g
    rw [pow_succ _ (2*k+1),← mul_div_assoc,mul_comm x]
  simp_rw [he]
  rw [← tsum_mul_left]
  exact hasDerivAt_tsum_of_isPreconnected
    ((Real.summable_pow_div_factorial (r^2)).mul_left (2*r)) isOpen_Ioo isPreconnected_Ioo
      (fun k y _ => hd k y) hb hx hz hx

/-- Consecutive terms of the exponential series replace the Wallis integrals. -/
theorem bessel_le_squares (x : ℝ) :
    besselOne (2*x) ≤ ∑' k : ℕ, (x^k / (k.factorial:ℝ))^2 := by
  let u := fun k : ℕ => x^k / (k.factorial:ℝ)
  have hs : Summable (fun k => (u k)^2) := Summable.of_norm_bounded
    (Real.summable_pow_div_factorial (|x|^2)) (square_control _ (abs_nonneg _) x le_rfl)
  have ht : HasSum (fun k => u k * u (k+1)) (besselOne (2*x)) := by
    refine (bessel_extension.1 (2*x)).congr_fun fun k => ?_
    unfold u
    rw [show 2*x/2 = x by ring,div_mul_div_comm,← pow_add,show k+(k+1)=2*k+1 by omega]
  have h := hs.sum_add_tsum_nat_add 1
  have hw := (hs.hasSum.add (hs.comp_injective (add_left_injective 1)).hasSum)
  simp only [Function.comp_apply] at hw
  have hv := hasSum_le (f := fun k => u k*u (k+1) + u k*u (k+1))
    (fun k => by nlinarith [sq_nonneg (u k - u (k+1))]) (ht.add ht) hw
  change besselOne (2*x) ≤ ∑' k, u k ^ 2
  simp only [Finset.sum_range_one] at h
  linarith [sq_nonneg (u 0)]

theorem endpoint_mono :
    MonotoneOn (fun x => x * Real.exp (-2*x) * besselOne (2*x)) (Set.Ici 0) := by
  have hd (x : ℝ) : HasDerivAt (fun y => y * Real.exp (-2*y) * besselOne (2*y))
      (2*x * Real.exp (-2*x) *
        ((∑' k : ℕ, (x^k / (k.factorial:ℝ))^2) - besselOne (2*x))) x := by
    convert ((hasDerivAt_id' x).const_mul (-2)).exp.mul (bessel_product_deriv x) using 1
    · ext y; simp only [Pi.mul_apply]; ring
    · ring
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have h : 0 ≤ x := interior_subset hx
  rw [(hd x).deriv]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (bessel_le_squares x))

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
