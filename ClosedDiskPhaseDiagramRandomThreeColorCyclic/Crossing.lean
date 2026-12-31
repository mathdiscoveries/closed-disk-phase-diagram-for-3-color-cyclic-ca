/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Mixture

/-! # First positive crossing in an oriented marked circle -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


/-- Remove the last mark until the remaining word first reaches positive total. -/
theorem positive_crossing {I : Type} (x : I → ℝ) (w : I → ℤ)
    (hi : Function.Injective x) (hw : ∀ i, w i ≤ 1)
    (s : Finset I) (hs : 0 < ∑ i ∈ s, w i) :
    ∃ j ∈ s, w j = 1 ∧ ∑ i ∈ s, (if x i < x j then w i else 0) = 0 := by
  induction s using Finset.strongInductionOn
  · rename_i s ih
    have hn : s.Nonempty := by
      by_contra! h
      simp [h] at hs
    obtain ⟨j,hj,hm⟩ := Finset.exists_max_image s x hn
    have he := Finset.sum_erase_add _ w hj
    by_cases ha : 0 < ∑ i ∈ s.erase j, w i
    · obtain ⟨k,hk,h₁,h₂⟩ := ih _ (Finset.erase_ssubset hj) ha
      have hk' := (Finset.mem_erase.mp hk).2
      refine ⟨k,hk',h₁,?_⟩
      rw [← Finset.sum_erase_add _ _ hj,h₂, ite_eq_right (not_lt_of_ge (hm k hk')), zero_add]
    have hle := hw j
    refine ⟨j,hj,by omega,?_⟩
    rw [← Finset.sum_erase_add _ _ hj,ite_eq_right (lt_irrefl _),add_zero]
    have hz : ∑ i ∈ s.erase j, w i = 0 := by omega
    refine Eq.trans ?_ hz
    apply Finset.sum_congr rfl
    intro i hii
    obtain ⟨hne,his⟩ := Finset.mem_erase.mp hii
    exact ite_eq_left (lt_of_le_of_ne (hm i his) (hi.ne hne))

theorem total_sign (k : Counts) : 0 ≤ ∑ i, sign k i := by
  simp only [sign,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  split_ifs <;> simp <;> omega

theorem arc_order (k : Counts) (x : Mark k → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico (0:ℝ) 1) (hi : Function.Injective x) (i : Mark k) :
    Function.Injective (arc k x i) ∧ ∀ j, j ≠ i → arc k x i j < 1 := by
  have hx' (j) : 0 ≤ x j ∧ x j < 1 := hx j
  constructor
  · intro a b he
    have h₁ := hx' a
    have h₂ := hx' b
    apply hi
    simp only [arc] at he
    split_ifs at he <;> linarith
  · intro j hj
    have h₁ := hx' j
    have h₂ := hx' i
    have hn := hi.ne hj
    simp only [arc]
    split_ifs <;> grind

theorem negative_stop (k : Counts) (x : Mark k → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico (0:ℝ) 1) (hi : Function.Injective x)
    (i : Mark k) (hs : sign k i = -1) :
    ∃ j, sign k j = 1 ∧ balance k x i j = 0 ∧ arc k x i j < 1 := by
  have hw (a : Mark k) : sign k a ≤ 1 := by
    rcases a with a|a|a <;> simp [sign] <;> split_ifs <;> norm_num
  have hpos : 0 < ∑ j ∈ Finset.univ.erase i, sign k j := by
    have he := Finset.sum_erase_add Finset.univ (sign k) (Finset.mem_univ i)
    have := total_sign k
    omega
  obtain ⟨ha,hb⟩ := arc_order k x hx hi i
  obtain ⟨j,hj,h₁,h₂⟩ := positive_crossing _ _ ha hw _ hpos
  have hlt := hb j (Finset.mem_erase.mp hj).1
  refine ⟨j,h₁,?_,hlt⟩
  have he : arc k x i i = 1 := by simp [arc]
  rw [balance,← Finset.sum_erase_add _ _ (Finset.mem_univ i),h₂,he,
    ite_eq_right (not_lt_of_ge hlt.le),add_zero]

theorem spike_free_short (k : Counts) (hk : k.2.2 = 0) (x : Mark k → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico (0:ℝ) 1) (hi : Function.Injective x) :
    stepSpikeMax k x < 1 := by
  by_cases hne : Nonempty (Mark k)
  · unfold stepSpikeMax
    generalize hg : (fun i : Mark k => if sign k i = 1 then (0:TimePoint) else
      ⨅ j : Mark k, if (sign k j = 1 ∨ (sign k i = 0 ∧ sign k j = 0)) then
        if balance k x i j = 0 then Set.projIcc 0 1 time_order (arc k x i j) else 1
      else 1) = f
    obtain ⟨i,h⟩ := max_attained f
    rw [← h, ← hg]
    dsimp only
    split_ifs with hp
    · exact zero_lt_one
    have hs : sign k i = -1 := by
      rcases i with i|i|i
      · simp [sign] at hp ⊢; grind
      · simp [sign] at hp ⊢; grind
      · have := i.isLt; omega
    obtain ⟨j,hj,hb,ha⟩ := negative_stop k x hx hi i hs
    refine lt_of_le_of_lt (iInf_le _ j) ?_
    rw [ite_eq_left (Or.inl hj), ite_eq_left hb]
    change (Set.projIcc 0 1 time_order (arc k x i j)).val < (1:ℝ)
    simp [Set.projIcc,ha]
  · have h : stepSpikeMax k x = 0 := bot_unique (iSup_le fun i => (hne ⟨i⟩).elim)
    rw [h]; exact zero_lt_one

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
