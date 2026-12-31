/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PairProbability
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.FixedDensity
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.AtomSeries

/-! # Summing the ordered pairs by the two signs -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

variable (k : Counts)
local notation "U" => (volume.restrict (Set.Ico (0:ℝ) 1))
local notation "D" => (Σ p : Mark k, {i // i ≠ p})
local notation "volMark" => (Measure.pi (fun _ : Mark k => U))

theorem ordered_sum (f : ℤ → ℤ → ℝ) :
    (∑ q : D, f (sign k q.1) (sign k q.2.val)) =
      let a := (↑(max k.1 k.2.1) : ℝ)
      let b := (↑(min k.1 k.2.1) : ℝ)
      let c := (k.2.2 : ℝ)
      a * (a*f 1 1 + b*f 1 (-1) + c*f 1 0 - f 1 1) +
      b * (a*f (-1) 1 + b*f (-1) (-1) + c*f (-1) 0 - f (-1) (-1)) +
      c * (a*f 0 1 + b*f 0 (-1) + c*f 0 0 - f 0 0) := by
  let g := fun u => (↑(max k.1 k.2.1) : ℝ) * f u 1 + (↑(min k.1 k.2.1) : ℝ) * f u (-1)
    + k.2.2 * f u 0 - f u u
  have h (p : Mark k) :
      (∑ i : {i // i ≠ p}, f (sign k p) (sign k i.val)) = g (sign k p) := by
    unfold g
    apply eq_sub_of_add_eq
    rw [omit_sum p (fun i => f (sign k p) (sign k i)),signed_sum k (f (sign k p))]
    simp only [nsmul_eq_mul]
  rw [Fintype.sum_sigma]
  simp_rw [h]
  rw [signed_sum k g]
  simp only [nsmul_eq_mul,g]

theorem eligible_sum :
    (∑ q : D, pairWeight k (sign k q.1) (sign k q.2.val)) =
      let a := max k.1 k.2.1
      let b := min k.1 k.2.1
      let c := (k.2.2 : ℝ)
      (if a = b then
        (b:ℝ) + c*(c-1)*bridgeFactor ((a:ℝ)+(c-2)) b 0 else 0) +
      (if a = b+1 then c*a*bridgeFactor ((a:ℝ)+(c-2)) b 0 else 0) := by
  rw [ordered_sum k (pairWeight k)]
  generalize ha : max k.1 k.2.1 = a
  generalize hb : min k.1 k.2.1 = b
  norm_num [pairWeight,startEnd,ha,hb]
  have hf (n : ℝ) : n*n*bridgeFactor (n + -1) (n + -1) 0 = n := by
    by_cases h : n + -1 = 0
    · rw [show n = 1 by linarith]
      norm_num [bridgeFactor]
    by_cases hn : n = 0
    · simp [hn]
    rw [bridgeFactor,ite_eq_right h,zero_add,zero_add,div_self h,show n + -1 + 1 = n by ring]
    field_simp
  split_ifs <;> try omega
  all_goals
    first
    | solve | ring
    | have h : a = b := by omega
      rw [h]
      linear_combination hf b

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
