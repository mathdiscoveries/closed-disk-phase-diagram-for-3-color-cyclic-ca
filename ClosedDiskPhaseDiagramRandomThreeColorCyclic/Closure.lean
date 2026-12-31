/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Moments
public import Mathlib.Analysis.Real.Sqrt

/-! # The endpoint correction for a ring and the Lindeberg cutoff -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem delta_bound (a b : Fin 3) : |deltaColor a b| ≤ 1 := by
  unfold deltaColor
  split_ifs <;> norm_num

/-- The drift corrections cancel along each open path. -/
theorem centered_sum (p : ColorProbTriple) (x : ℕ → Fin 3) (k : ℕ) :
    ∑ i ∈ Finset.range k, fluctuation p (x i) (x (i+1)) =
    (∑ i ∈ Finset.range k, deltaColor (x i) (x (i+1))) + drift p (x k) - drift p (x 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, fluctuation]
    ring

/-- Closing the last edge only changes the error at the final mesh point. -/
theorem ring_correction (p : ColorProbTriple) (x : ℕ → Fin 3) (n k : ℕ) (hk : k ≤ n) :
    |(∑ i ∈ Finset.range k, deltaColor (x i) (if i+1 = n then x 0 else x (i+1))) -
     (∑ i ∈ Finset.range k, fluctuation p (x i) (x (i+1)))| ≤
      if k < n then 2 else 4 := by
  have h (l : ℕ) (hl : l < n) :
      (∑ i ∈ Finset.range l, deltaColor (x i) (if i+1 = n then x 0 else x (i+1))) =
        ∑ i ∈ Finset.range l, deltaColor (x i) (x (i+1)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_right (show i+1 ≠ n by have := Finset.mem_range.mp hi; omega)]
  rw [centered_sum]
  obtain ⟨a,b⟩ := abs_le.mp (drift_formula p (x 0)).2.1
  obtain ⟨c,d⟩ := abs_le.mp (drift_formula p (x k)).2.1
  split_ifs with ht
  · rw [h k ht]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have he : k = n := by omega
    subst n
    cases k with
    | zero => norm_num
    | succ l =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,h l (Nat.lt_succ_self l),ite_eq_left rfl]
      obtain ⟨e,f⟩ := abs_le.mp (delta_bound (x l) (x 0))
      obtain ⟨g,j⟩ := abs_le.mp (delta_bound (x l) (x (l+1)))
      exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Uniform cutoff for all the summands in the conditional Lindeberg condition. -/
theorem lindeberg_cutoff (q : ℕ → ColorProbTriple)
    (h : Tendsto (fun n => intensity n (q n)) atTop atTop) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a b, |fluctuation (q n) a b / Real.sqrt (18 * intensity n (q n))| < ε := by
  have ht := Real.tendsto_sqrt_atTop.comp (h.const_mul_atTop (by norm_num : (0:ℝ) < 18))
  have hv := (tendsto_const_nhds (x := (3:ℝ))).div_atTop ht
  filter_upwards [hv.eventually (gt_mem_nhds he)] with n hn a b
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (fluctuation_bound _ _ _)
    (Real.sqrt_nonneg _)) hn

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
