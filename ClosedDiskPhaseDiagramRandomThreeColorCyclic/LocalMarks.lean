/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Lift
public import Mathlib.Tactic.FinCases

/-! # Exact plateau decomposition for a general three-color word -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing

variable {n : ℕ} [NeZero n]

/-- The offset from the current plateau is 2 at a two entered from a one,
and −1 at every other two. It is the color itself at zeros and ones. -/
def offset (x : Fin n → Fin 3) (j : Fin n) : ℤ :=
  if x j = 2 then (if x (j-1) = 1 then 2 else -1) else (x j).val

/-- The jump in plateau number at a two is the difference between the
indicators of a one on its left and on its right. -/
def jump (x : Fin n → Fin 3) (j : Fin n) : ℤ :=
  if x j = 2 then (if x (j-1) = 1 then 1 else 0) - (if x (j+1) = 1 then 1 else 0) else 0

/-- A two with a neighbor of color one carries a signed step or a spike. -/
def marked (x : Fin n → Fin 3) (j : Fin n) : Prop :=
  x j = 2 ∧ (x (j-1) = 1 ∨ x (j+1) = 1)

theorem jump_edge (x : Fin n → Fin 3) (j : Fin n) :
    edge x j = offset x (j+1) - offset x j + 3 * jump x j := by
  simp only [edge,offset,jump,add_sub_cancel_right]
  generalize x (j-1) = a
  generalize x (j+1) = c
  generalize x j = b
  revert a b c
  decide

theorem jump_sum (x : Fin n → Fin 3) : winding x = 3 * ∑ j, jump x j := by
  simp_rw [winding,jump_edge,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
  have h : ∑ j, offset x (j+1) = ∑ j, offset x j :=
    Equiv.sum_comp (Equiv.addRight 1) (offset x)
  rw [h,sub_self,zero_add]

theorem jump_reverse (x : Fin n → Fin 3) (j : Fin n) :
    jump (fun i => x (-i)) j = -jump x (-j) ∧
      (marked (fun i => x (-i)) j ↔ marked x (-j)) := by
  simp only [jump,marked,show -(j-1) = -j+1 by abel,show -(j+1) = -j-1 by abel]
  constructor
  · split <;> omega
  tauto

theorem offset_bounds (x : Fin n → Fin 3) (j : Fin n) :
    -1 ≤ offset x j ∧ offset x j ≤ 2 ∧ (x j = 1 → offset x j = 1) ∧
    (offset x j = 2 ↔ marked x j ∧ 0 ≤ jump x j) ∧
    (jump x j ≠ 0 → marked x j) ∧ (jump x j = -1 → offset x j = -1) ∧
    -1 ≤ jump x j ∧ jump x j ≤ 1 := by
  unfold offset jump marked
  generalize x (j-1) = a
  generalize x (j+1) = c
  generalize x j = b
  revert a b c
  decide

/-- Subtracting the local offset gives the height of the oriented plateau
before any jump at the current position. -/
def baseHeight (x : Fin n → Fin 3) (j : ℤ) := height x j - offset (oriented x) j

theorem base_step (x : Fin n → Fin 3) (j : ℤ) :
    baseHeight x (j+1) = baseHeight x j + 3 * jump (oriented x) j := by
  have h := height_step x j
  rw [jump_edge] at h
  simp only [baseHeight,Int.cast_add,Int.cast_one]
  omega

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
