/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PairOrder

/-! # Lower and upper events for each possible last pair -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

variable {k : Counts} (p : Mark k) (j : {i // i ≠ p})
local notation "A" => {i // i ≠ p}
local notation "W" => (fun i : A => sign k (Subtype.val i))
local notation "U" => (volume.restrict (Set.Ico (0:ℝ) 1))

/-- In the upper event every failure of separation is admitted. The lower
event requires separation and the prescribed order. -/
def cutOrders (upper : Bool) (ε : ℝ) : Set (A → ℝ) :=
  if upper then pairOrders p j ∪ {y | clearCut j ε y}ᶜ
  else pairOrders p j ∩ {y | clearCut j ε y}

/-- A long arc satisfying the indicated order test in pivot coordinates. -/
def pairEvent (upper : Bool) (ε : ℝ) : Set (Mark k → ℝ) :=
  {x | 1-ε < arc k x p j.val ∧ (fun i : A => arc k x p i.val) ∈ cutOrders p j upper ε}

variable (upper : Bool)

theorem cutOrders_measurable (ε : ℝ) : MeasurableSet (cutOrders p j upper ε) := by
  unfold cutOrders
  split
  · exact (orders_measurable p j).union (clear_measurable j ε).compl
  exact (orders_measurable p j).inter (clear_measurable j ε)

theorem pairEvent_measurable (ε : ℝ) : MeasurableSet (pairEvent p j upper ε) := by
  have ha (i) : Measurable (fun x => arc k x p i) := by
    by_cases h : k.1 < k.2.1 <;> simp only [arc,h] <;>
      exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      (by fun_prop) (by fun_prop)
  exact (measurableSet_lt measurable_const (ha j.val)).inter
    ((Measurable.of_eval (f := fun x i => arc k x p (Subtype.val i)) (fun i : A => ha i.val)) (cutOrders_measurable p j upper ε))

theorem pair_ratio {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1) :
    (Measure.pi (fun _ : Mark k => U)).real (pairEvent p j upper ε) / ε =
      (Measure.pi (fun _ : A => U)).real (cutOrders p j upper ε) := by
  let S := cutOrders p j upper ε
  have hm : MeasurableSet S := cutOrders_measurable p j upper ε
  have hi (y t) : Function.update y j t ∈ S ↔ y ∈ S := by
    simp only [S,cutOrders]
    split <;> simp only [Set.mem_union,Set.mem_compl_iff,Set.mem_inter_iff,Set.mem_ofPred_eq,
      orders_update,clear_update]
  rw [← cut_mass j S hm hi he hu,measureReal_def,measureReal_def,
    ← oriented_pivot p {y | 1-ε < y j ∧ y ∈ S} ((measurableSet_lt measurable_const (measurable_pi_apply j)).inter hm)]
  rfl

theorem pair_limit :
    Tendsto (fun ε => (Measure.pi (fun _ : Mark k => U)).real (pairEvent p j upper ε) / ε)
      (𝓝[>] (0:ℝ)) (𝓝 ((Measure.pi (fun _ : A => U)).real (pairOrders p j))) := by
  refine (cut_convergence _ _ (cutOrders_measurable p j upper) (orders_measurable p j) ?_).congr' ?_
  · filter_upwards [clear_eventually j] with y hy
    filter_upwards [hy] with ε h
    cases upper <;> simp [cutOrders,h]
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with ε he hu
  exact (pair_ratio p j upper he (le_of_lt hu)).symm

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
