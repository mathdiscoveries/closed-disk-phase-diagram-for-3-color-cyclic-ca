/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SpikeBound

/-! # Characterizing a full turn by strict interior balances -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical



variable {k : Counts} {x : Mark k → ℝ} (hx : ∀ i, x i ∈ Set.Ico (0:ℝ) 1)
  (hi : Function.Injective x)
include hx hi

theorem whole_balance (i : Mark k) (hs : sign k i = 0) :
    balance k x i i = ∑ j, sign k j := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j = i
  · simp [e,hs]
  have h := (arc_order k x hx hi i).2 j e
  rw [show arc k x i i = 1 by simp [arc],ite_eq_left h]

/-- Detect an earlier stopping point by the first positive crossing. -/
theorem spike_prefix (i : Mark k) (hs : sign k i = 0)
    (hn : ∀ j, j ≠ i → sign k j ≠ -1 → balance k x i j ≠ 0) (j : Mark k) :
    balance k x i j ≤ 0 := by
  by_contra! h
  unfold balance at h
  rw [← Finset.sum_filter] at h
  obtain ⟨a,ha,hw,he⟩ := positive_crossing _ _ (arc_order k x hx hi i).1
    (fun l => by have := sign_cases k l; omega) _ h
  have hlt := (Finset.mem_filter.mp ha).2
  refine hn a (by rintro rfl; omega) (by omega) ?_
  rw [balance,← Finset.sum_filter]
  rw [← Finset.sum_filter,Finset.filter_filter] at he
  convert he using 2
  ext l
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h' => ⟨lt_trans h' hlt,h'⟩,And.right⟩

theorem full_turn_iff :
    stepSpikeMax k x = 1 ↔ k.1 = k.2.1 ∧ ∃ i, sign k i = 0 ∧
      ∀ j, j ≠ i → sign k j = -1 ∨ balance k x i j < 0 := by
  constructor
  · intro h
    have : Nonempty (Mark k) := by
      by_contra hn
      have hz : stepSpikeMax k x = 0 := bot_unique (iSup_le fun i => (hn ⟨i⟩).elim)
      exact zero_ne_one (hz.symm.trans h)
    unfold stepSpikeMax at h
    generalize hg : (fun i : Mark k => if sign k i = 1 then (0:TimePoint) else
      ⨅ j : Mark k, if (sign k j = 1 ∨ (sign k i = 0 ∧ sign k j = 0)) then
        if balance k x i j = 0 then Set.projIcc 0 1 time_order (arc k x i j) else 1
      else 1) = f at h
    obtain ⟨i,he⟩ := max_attained f
    rw [← he,← hg] at h
    dsimp only at h
    split_ifs at h with hp
    · exact (zero_ne_one h).elim
    have hn (j) (hlt : arc k x i j < 1)
        (hj : sign k j = 1 ∨ (sign k i = 0 ∧ sign k j = 0)) : balance k x i j ≠ 0 := by
      intro hb
      apply ne_of_lt _ h
      refine lt_of_le_of_lt (iInf_le _ j) ?_
      rw [ite_eq_left hj,ite_eq_left hb]
      change (Set.projIcc 0 1 time_order (arc k x i j)).val < (1:ℝ)
      simp [Set.projIcc,hlt]
    have hs : sign k i = 0 := by
      rcases sign_cases k i with hm|hs|h'
      · obtain ⟨j,hj,hb,ha⟩ := negative_stop k x hx hi i hm
        exact (hn j ha (.inl hj) hb).elim
      · exact hs
      · contradiction
    have hn' (j) (hj : j ≠ i) (hw : sign k j ≠ -1) :=
      hn j ((arc_order k x hx hi i).2 _ hj) (by have := sign_cases k j; omega)
    have hb := spike_prefix hx hi i hs hn'
    constructor
    · have hz := hb i
      rw [whole_balance hx hi i hs] at hz
      simp only [sign,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] at hz
      split_ifs at hz <;> simp at hz <;> omega
    · exact ⟨i,hs,fun j hj => or_iff_not_imp_left.mpr fun h' =>
        lt_of_le_of_ne (hb j) (hn' j hj h')⟩
  · rintro ⟨_,i,hs,hn⟩
    apply top_unique
    unfold stepSpikeMax
    refine le_iSup_of_le i ?_
    rw [ite_eq_right (by omega)]
    refine le_iInf fun j => ?_
    by_cases he : j = i
    · subst j
      split_ifs <;> simp [arc,Set.projIcc] <;> rfl
    have := hn j he
    split_ifs <;> first | exact le_rfl | omega

theorem full_turn_unique (i j : Mark k) (si : sign k i = 0) (sj : sign k j = 0)
    (bi : ∀ l, l ≠ i → sign k l = -1 ∨ balance k x i l < 0)
    (bj : ∀ l, l ≠ j → sign k l = -1 ∨ balance k x j l < 0) : i = j := by
  by_contra hn
  have ha : arc k x i j + arc k x j i ≤ 1 := by
    have h₁ := (arc_order k x hx hi i).2 j (Ne.symm hn)
    have h₂ := (arc_order k x hx hi j).2 i hn
    have h₃ : arc k x i i = 1 := by simp [arc]
    rcases arc_split hx i j i with h|h <;> linarith
  have h := balance_compose hx hi i j i ha
  rw [whole_balance hx hi i si] at h
  have := total_sign k
  specialize bi j (Ne.symm hn)
  specialize bj i hn
  omega

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
