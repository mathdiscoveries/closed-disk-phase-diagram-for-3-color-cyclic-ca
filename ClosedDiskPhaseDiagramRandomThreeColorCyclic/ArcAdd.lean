/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Crossing

/-! # Concatenation of directed arcs and their signed interiors -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


variable {k : Counts} {x : Mark k → ℝ} (hx : ∀ i, x i ∈ Set.Ico (0:ℝ) 1)
include hx

theorem arc_bounds (i j : Mark k) : 0 < arc k x i j ∧ arc k x i j ≤ 1 := by
  have hi := hx i
  have hj := hx j
  simp only [Set.mem_Ico] at hi hj
  simp only [arc]
  split_ifs <;> constructor <;> linarith

/-- The directed difference is unchanged modulo one when the cut moves. -/
theorem arc_split (i j l : Mark k) :
    arc k x i j + arc k x j l = arc k x i l ∨
    arc k x i j + arc k x j l = arc k x i l + 1 := by
  let y := fun a => if k.1 < k.2.1 then -x a else x a
  have he (a b) :
      arc k x a b = y b - y a ∨ arc k x a b = 1 + (y b - y a) := by
    simp only [y,arc]
    split_ifs <;> first | left; ring1 | right; ring1
  obtain ⟨h₁,h₂⟩ := arc_bounds hx i j
  obtain ⟨h₃,h₄⟩ := arc_bounds hx j l
  obtain ⟨h₅,h₆⟩ := arc_bounds hx i l
  rcases he i j with a|a <;> rcases he j l with b|b <;> rcases he i l with c|c <;>
    first | left; linarith | right; linarith

theorem arc_compose (i j l : Mark k) (h : arc k x i j + arc k x j l ≤ 1) :
    arc k x i l = arc k x i j + arc k x j l := by
  rcases arc_split hx i j l with he|he
  · exact he.symm
  linarith [(arc_bounds hx i l).1]

/-- The cut point itself contributes once to the sum over the longer arc. -/
theorem balance_compose (hi : Function.Injective x) (i j l : Mark k)
    (h : arc k x i j + arc k x j l ≤ 1) :
    balance k x i l = balance k x i j + sign k j + balance k x j l := by
  have he := arc_compose hx i j l h
  have hs : sign k j = ∑ a : Mark k, if a = j then sign k a else 0 := by simp
  unfold balance
  rw [hs,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hg := (arc_bounds hx j l).1
  have hf := (arc_bounds hx j a).1
  have hu := (arc_bounds hx j a).2
  by_cases ha : a = j
  · subst a
    have hj : arc k x j j = 1 := by simp [arc]
    rw [ite_eq_left (show arc k x i j < arc k x i l by linarith),
      ite_eq_right (lt_irrefl _),ite_eq_left rfl,hj,
      ite_eq_right (not_lt_of_ge (arc_bounds hx j l).2)]
    simp
  have hn := (arc_order k x hx hi i).1.ne ha
  rw [ite_eq_right ha,add_zero]
  rcases arc_split hx i j a with heq|heq
  · rw [ite_eq_right (show ¬arc k x i a < arc k x i j by linarith),zero_add]
    simp only [show arc k x i a < arc k x i l ↔ arc k x j a < arc k x j l by
      constructor <;> intro <;> linarith]
  · have ht : arc k x i a < arc k x i j := lt_of_le_of_ne (by linarith) hn
    rw [ite_eq_left ht,ite_eq_left (show arc k x i a < arc k x i l by linarith),
      ite_eq_right (show ¬arc k x j a < arc k x j l by linarith [(arc_bounds hx i a).1]),
      add_zero]

/-- Threshold form of the stopping rule, below the cap of one full turn. -/
theorem stop_le {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    (stepSpikeMax k x).val ≤ t ↔
    ∀ i, sign k i ≠ 1 → ∃ j,
      (sign k j = 1 ∨ sign k i = 0 ∧ sign k j = 0) ∧
      balance k x i j = 0 ∧ arc k x i j ≤ t := by
  change stepSpikeMax k x ≤ (⟨t,ht,hu.le⟩ : TimePoint) ↔ _
  have hp (i j) : (Set.projIcc 0 1 time_order (arc k x i j)).val = arc k x i j := by
    obtain ⟨ha,hb⟩ := arc_bounds hx i j
    simp [Set.projIcc,ha.le,hb]
  have hn : ¬ (1 : TimePoint) ≤ ⟨t,ht,hu.le⟩ := not_le.mpr hu
  unfold stepSpikeMax
  rw [iSup_le_iff]
  constructor
  · intro h i hi
    have h' := h i
    rw [ite_eq_right hi] at h'
    have : Nonempty (Mark k) := ⟨i⟩
    generalize hg : (fun j : Mark k => if sign k j = 1 ∨ sign k i = 0 ∧ sign k j = 0 then
          if balance k x i j = 0 then Set.projIcc 0 1 time_order (arc k x i j) else 1 else 1) = f at h'
    obtain ⟨j,hj⟩ := min_attained f
    rw [← hj,← hg] at h'
    dsimp only at h'
    split_ifs at h' with ha hb
    · exact ⟨j,ha,hb,(hp i j) ▸ (show (Set.projIcc 0 1 time_order (arc k x i j)).val ≤ t from h')⟩
    · exact (hn h').elim
    · exact (hn h').elim
  intro h i
  split_ifs with hi
  · exact bot_le
  obtain ⟨j,ha,hb,hc⟩ := h i hi
  refine iInf_le_of_le j ?_
  rw [ite_eq_left ha,ite_eq_left hb]
  change (Set.projIcc 0 1 time_order (arc k x i j)).val ≤ t
  rw [hp]
  exact hc

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
