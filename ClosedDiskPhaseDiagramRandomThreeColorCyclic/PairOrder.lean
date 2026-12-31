/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PivotMass
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.CutMass
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.IsolatedArc
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.LastMark

/-! # The interior word of an isolated long arc -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

variable {k : Counts} (p : Mark k) (j : {i // i ≠ p})
local notation "A" => {i // i ≠ p}
local notation "W" => (fun i : A => sign k (Subtype.val i))
local notation "U" => (volume.restrict (Set.Ico (0:ℝ) 1))

/-- A negative start ignores interior spikes. A spike start retains them. -/
def active : Finset A :=
  Finset.univ.filter fun i => i ≠ j ∧ (sign k p = 0 ∨ W i ≠ 0)

/-- The order condition on the interior marks, independent of the end location. -/
def pairOrders : Set (A → ℝ) :=
  {y | startEnd (sign k p) (sign k j.val) ∧ (∑ i ∈ active p j, W i) = 0 ∧
    survives W (active p j) y}

theorem orders_measurable : MeasurableSet (pairOrders p j) :=
  (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (survival_set W _))

theorem orders_update (y : A → ℝ) (t : ℝ) :
    Function.update y j t ∈ pairOrders p j ↔ y ∈ pairOrders p j := by
  have h (i) (hi : i ∈ active p j) : Function.update y j t i = y i :=
    Function.update_of_ne (Finset.mem_filter.mp hi).2.1 _ _
  simp only [pairOrders,Set.mem_ofPred_eq,survives]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [h i hi]
  have he := Finset.sum_congr (s₁ := active p j) (s₂ := active p j)
    (f := fun a => if y i ≤ Function.update y j t a then W a else 0)
    (g := fun a => if y i ≤ y a then W a else 0) rfl (fun a ha => by rw [h a ha])
  rw [he]

theorem orders_iff {x : Mark k → ℝ} (hx : ∀ i, x i ∈ Set.Ico (0:ℝ) 1)
    (hl : ∀ a : A, a ≠ j → arc k x p a.val < arc k x p j.val) :
    (fun l : A => arc k x p l.val) ∈ pairOrders p j ↔
      startEnd (sign k p) (sign k j.val) ∧ balance k x p j.val = 0 ∧
      ∀ l, l ≠ p → l ≠ j.val → canEnd k p l → balance k x p l < 0 := by
  let y := fun l : A => arc k x p l.val
  have he (l : A) : balance k x p l.val =
      ∑ i ∈ active p j, if y i < y l then W i else 0 := by
    have h := omit_sum p (fun i => if arc k x p i < y l then sign k i else 0)
    have hpp : arc k x p p = 1 := by simp [arc]
    rw [hpp,ite_eq_right (not_lt.mpr (arc_bounds hx p l.val).2),add_zero] at h
    refine h.symm.trans ?_
    rw [active,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    change (if y i < y l then W i else 0) = _
    by_cases hij : i = j
    · subst i
      have hn : ¬ y j < y l := not_lt.mpr (if h : l = j then by rw [h] else (hl l h).le)
      simp [hn]
    by_cases hw : W i = 0 <;> simp [hij,hw]
  have hj : balance k x p j.val = ∑ i ∈ active p j, W i := by
    rw [he]
    exact Finset.sum_congr rfl fun i hi => ite_eq_left (hl i (Finset.mem_filter.mp hi).2.1)
  simp only [pairOrders,Set.mem_ofPred_eq,← hj]
  refine and_congr_right fun _ => and_congr_right fun hz => ?_
  have hs (l : A) : balance k x p l.val +
      (∑ i ∈ active p j, if y l ≤ y i then W i else 0) = 0 := by
    refine Eq.trans ?_ (hj.symm.trans hz)
    rw [he,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : y i < y l
    · simp [h,not_le.mpr h]
    simp [h,not_lt.mp h]
  change survives W (active p j) y ↔ _
  constructor
  · intro h l hp hne hc
    let a : A := ⟨l,hp⟩
    unfold canEnd at hc
    have ha : a ∈ active p j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun e => hne (congrArg Subtype.val e),show sign k p = 0 ∨ sign k l ≠ 0 by omega⟩
    have hd := h a ha
    change sign k l = -1 ∨ _ at hd
    have ht := hs a
    change balance k x p l + _ = 0 at ht
    omega
  intro h i hi
  have hh := (Finset.mem_filter.mp hi).2
  change i ≠ j ∧ (sign k p = 0 ∨ sign k i.val ≠ 0) at hh
  change sign k i.val = -1 ∨ _
  by_cases hn : sign k i.val = -1
  · exact .inl hn
  have hc : canEnd k p i.val := by
    unfold canEnd
    have := sign_cases k i.val
    omega
  have := h i.val i.property (fun e => hh.1 (Subtype.ext e)) hc
  have := hs i
  omega

theorem orders_long {x : Mark k → ℝ} (hx : ∀ i, x i ∈ Set.Ico (0:ℝ) 1)
    (hi : Function.Injective x) {ε : ℝ} (he : 0 < ε) (hu : ε < 1/4)
    (hj : 1-ε < arc k x p j.val) (hc : clearCut j ε (fun l => arc k x p l.val)) :
    (1-ε < (stepSpikeMax k x).val ∧ (stepSpikeMax k x).val < 1) ↔
      (fun l : A => arc k x p l.val) ∈ pairOrders p j := by
  rw [sole_long_arc hx hi (by linarith : 0 ≤ 1-ε) j.property.symm hj
    (isolated_arc hx hi p j he hu hj hc),orders_iff p j hx]
  intro a ha
  exact (hc.1 a ha).2.trans (by linarith)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
