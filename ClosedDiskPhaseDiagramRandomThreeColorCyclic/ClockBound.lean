/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.CountLimit
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SiteClock

/-! # Control of the random times of the embedded walk -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n m : ℕ} [NeZero n] [NeZero m] {p : ColorProbTriple} {v : Fin n → ℤ}
    {ε : ℝ} (hc : ∀ j ≤ n, |sampleCount p (prefixSites n j) v - (j:ℝ)/n| < 2*ε)

include hc

omit [NeZero m] in
theorem clock_size : |((activeSites v).card:ℝ)/(2*intensity n p) - 1| < 2*ε := by
  have hn := NeZero.pos n
  simpa [sampleCount,prefixSites,div_self (by positivity : (n:ℝ) ≠ 0)] using hc n le_rfl

theorem clock_error (hs : (activeSites v).card = m) (i : ℤ) :
    |(siteClock ((activeSites v).orderEmbOfFin hs) i:ℝ)/n - (i:ℝ)/m| < 4*ε := by
  let e := (activeSites v).orderEmbOfFin hs
  have hn := NeZero.pos n
  have hm := NeZero.pos m
  have heq : (siteClock e i:ℝ)/n - (i:ℝ)/m = ((e i).val:ℝ)/n - ((i:Fin m).val:ℝ)/m := by
    have hv : (i:ℝ) = ((i:Fin m).val:ℝ) + ((i/(m:ℤ):ℤ):ℝ)*m := by
      exact_mod_cast (fin_lap (m := m) i).symm
    rw [siteClock,Int.cast_add,Int.cast_natCast,Int.cast_mul,Int.cast_natCast,hv]
    field_simp
    ring
  rw [heq]
  have h₀ := clock_size hc
  rw [hs] at h₀
  have h₁ := hc (e i).val (e i).isLt.le
  unfold sampleCount e at h₁
  rw [prefix_rank hs] at h₁
  have h₂ : |((i:Fin m).val:ℝ)/(2*intensity n p) - ((i:Fin m).val:ℝ)/m| < 2*ε := by
    rw [show ((i:Fin m).val:ℝ)/(2*intensity n p) - ((i:Fin m).val:ℝ)/m =
      ((i:Fin m).val:ℝ)/m * ((m:ℝ)/(2*intensity n p)-1) by
        rw [mul_sub,mul_one,← mul_div_assoc,div_mul_cancel₀ _ (by positivity)],abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((i:Fin m).val:ℝ)/m)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _)
      ((div_le_one (by positivity : 0 < (m:ℝ))).mpr (Nat.cast_le.mpr (i:Fin m).isLt.le))) h₀
  unfold e
  rw [abs_lt] at h₁ h₂ ⊢
  constructor <;> linarith

theorem clock_bound (hs : (activeSites v).card = m) (i j : ℤ) :
    let t := siteClock ((activeSites v).orderEmbOfFin hs)
    |((t j:ℝ)-t i)/n - ((j:ℝ)-i)/m| ≤ 8*ε := by
  intro t
  have hi := abs_lt.mp (clock_error hc hs i)
  have hj := abs_lt.mp (clock_error hc hs j)
  rw [sub_div,sub_div,abs_le]
  unfold t
  constructor <;> linarith

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
