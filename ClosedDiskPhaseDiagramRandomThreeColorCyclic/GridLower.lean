/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BinomialLimit

/-! # A lower bound for limits of sums on a uniform mesh -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Finset

theorem grid_fatou (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (A : ℕ → ℕ → ℝ≥0∞) (g : ℝ → ℝ≥0∞)
    (hz : ∀ x ∉ Set.Ioo (0:ℝ) 1, g x = 0)
    (h : ∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ j : ℕ → ℕ,
      Tendsto (fun i => (j i:ℝ)/N i) atTop (𝓝 x) →
      g x ≤ liminf (fun i => (N i:ℝ≥0∞) * A i (j i)) atTop) :
    (∫⁻ x, g x) ≤ liminf (fun i => ∑ j ∈ range (N i), A i j) atTop := by
  let I := fun i (j : ℕ) => Set.Ico ((j:ℝ)/N i) ((j+1:ℝ)/N i)
  let F := fun i (x : ℝ) => ∑ j ∈ range (N i),
    (I i j).indicator (fun _ => (N i:ℝ≥0∞) * A i j) x
  have hm (i j) : Measurable ((I i j).indicator (fun _ => (N i:ℝ≥0∞) * A i j)) :=
    measurable_const.indicator measurableSet_Ico
  have hF (i) : Measurable (F i) := Finset.measurable_fun_sum _ fun j _ => hm i j
  refine le_trans (lintegral_mono ?_) ((lintegral_liminf_le hF).trans (liminf_le_liminf ?_))
  · intro x
    by_cases hx : x ∈ Set.Ioo (0:ℝ) 1
    swap
    · rw [hz x hx]
      exact bot_le
    let j := fun i => ⌊x*(N i:ℝ)⌋₊
    have ht : Tendsto (fun i => (j i:ℝ)/N i) atTop (𝓝 x) :=
      (tendsto_nat_floor_mul_div_atTop hx.1.le).comp (tendsto_natCast_atTop_atTop.comp hN)
    refine (h x hx j ht).trans (liminf_le_liminf ?_)
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with i hi
    have hp : 0 < (N i:ℝ) := by exact_mod_cast hi
    have ha : 0 ≤ x*(N i:ℝ) := mul_nonneg hx.1.le hp.le
    have hj : j i < N i := (Nat.floor_lt ha).mpr (mul_lt_of_lt_one_left hp hx.2)
    have hc : x ∈ I i (j i) := by
      constructor
      · rw [div_le_iff₀ hp]; exact Nat.floor_le ha
      rw [lt_div_iff₀ hp]; exact Nat.lt_floor_add_one _
    unfold F
    refine le_trans ?_ (single_le_sum (f := fun j => (I i j).indicator (fun _ =>
      (N i:ℝ≥0∞) * A i j) x) (fun _ _ => bot_le) (mem_range.mpr hj))
    rw [Set.indicator_of_mem hc]
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with i hi
  unfold F
  rw [lintegral_finsetSum _ (fun j _ => hm i j)]
  refine sum_le_sum fun j _ => ?_
  rw [lintegral_indicator measurableSet_Ico,setLIntegral_const,Real.volume_Ico,
    ← sub_div,add_sub_cancel_left,ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div,mul_comm _ (A i j),mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by finiteness),mul_one]

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
