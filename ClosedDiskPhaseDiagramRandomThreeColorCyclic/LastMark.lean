/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.FullTurn

/-! # When the last mark in traversal order is the first stop -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


variable {k : Counts} {x : Mark k → ℝ} (hx : ∀ i, x i ∈ Set.Ico (0:ℝ) 1)
  (hi : Function.Injective x) {i j : Mark k}

/-- An admissible pair of start and end types. -/
def startEnd (u v : ℤ) : Prop := u ≠ 1 ∧ (v = 1 ∨ u = 0 ∧ v = 0)

/-- Signs that can end a balanced arc starting at i. -/
def canEnd (k : Counts) (i l : Mark k) : Prop :=
  sign k l = 1 ∨ sign k i = 0 ∧ sign k l = 0

include hx hi

theorem interior_nonpos (hl : ∀ l, l ≠ i → l ≠ j → arc k x i l < arc k x i j)
    (hn : ∀ l, l ≠ i → l ≠ j → canEnd k i l → balance k x i l ≠ 0)
    (l : Mark k) (hli : l ≠ i) (hlj : l ≠ j) :
    balance k x i l ≤ 0 := by
  by_contra! h
  unfold balance at h
  rw [← Finset.sum_filter] at h
  obtain ⟨a,ha,hw,he⟩ := positive_crossing _ _ (arc_order k x hx hi i).1
    (fun r => by have := sign_cases k r; omega) _ h
  have hlt := (Finset.mem_filter.mp ha).2
  have hai : a ≠ i := by
    rintro rfl
    have := (arc_bounds hx a l).2
    simp [arc] at hlt
    grind [arc]
  have haj : a ≠ j := fun h' => (hl l hli hlj).not_ge (h' ▸ hlt.le)
  refine hn a hai haj (.inl hw) ?_
  rw [balance,← Finset.sum_filter]
  rw [← Finset.sum_filter,Finset.filter_filter] at he
  convert he using 2
  ext r
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h' => ⟨lt_trans h' hlt,h'⟩,And.right⟩

theorem last_precludes_full (hij : i ≠ j)
    (hl : ∀ l, l ≠ i → l ≠ j → arc k x i l < arc k x i j)
    (hs : startEnd (sign k i) (sign k j)) (hb : balance k x i j = 0)
    (hn : ∀ l, l ≠ i → l ≠ j → canEnd k i l → balance k x i l ≠ 0) :
    (stepSpikeMax k x).val < 1 := by
  apply lt_of_le_of_ne (stepSpikeMax k x).property.2
  intro he
  obtain ⟨_,u,su,hu⟩ := (full_turn_iff hx hi).mp (Subtype.ext he)
  by_cases hui : u = i
  · subst u
    have := hu j hij.symm
    unfold startEnd at hs
    omega
  by_cases huj : u = j
  · subst u
    have hm := hu i hij
    have h₁ := (arc_order k x hx hi i).2 j hij.symm
    have h₂ := (arc_order k x hx hi j).2 i hij
    have h₃ : arc k x i i = 1 := by simp [arc]
    have ha : arc k x i j + arc k x j i ≤ 1 := by
      rcases arc_split hx i j i with h|h <;> linarith
    unfold startEnd at hs
    have hc := balance_compose hx hi i j i ha
    rw [whole_balance hx hi i (by omega)] at hc
    have := total_sign k
    omega
  have hm := hu j (Ne.symm huj)
  have hd := hl u hui huj
  have ha : arc k x i u + arc k x u j ≤ 1 := by
    rcases arc_split hx i u j with h|h <;>
      linarith [(arc_bounds hx i j).2,(arc_bounds hx u j).2]
  have hc := balance_compose hx hi i u j ha
  have := interior_nonpos hx hi hl hn u hui huj
  unfold startEnd at hs
  omega

/-- The sole long directed arc must be the first admissible stop. -/
theorem sole_long_arc {t : ℝ} (ht : 0 ≤ t) (hij : i ≠ j) (hlong : t < arc k x i j)
    (hshort : ∀ a b, a ≠ b → t < arc k x a b → a = i ∧ b = j) :
    (t < (stepSpikeMax k x).val ∧ (stepSpikeMax k x).val < 1) ↔
      startEnd (sign k i) (sign k j) ∧ balance k x i j = 0 ∧
      ∀ l, l ≠ i → l ≠ j → canEnd k i l → balance k x i l < 0 := by
  have hl (l) (hli : l ≠ i) (hlj : l ≠ j) : arc k x i l ≤ t :=
    not_lt.mp fun h => hlj (hshort i l hli.symm h).2
  have hl' := fun l h₁ h₂ => lt_of_le_of_lt (hl l h₁ h₂) hlong
  have ht1 := hlong.trans_le (arc_bounds hx _ _).2
  constructor
  · rintro ⟨h,h₁⟩
    have he := mt (stop_le hx ht ht1).mpr (not_le.mpr h)
    push Not at he
    obtain ⟨a,ha,hna⟩ := he
    obtain ⟨b,hb,hc,hd⟩ :=
      (stop_le hx (stepSpikeMax k x).property.1 h₁).mp le_rfl a ha
    have hab : a ≠ b := by
      rintro rfl
      rw [show arc k x a a = 1 by simp [arc]] at hd
      exact h₁.not_ge hd
    obtain ⟨rfl,rfl⟩ := hshort a b hab (hna b hb hc)
    have hn (l) (h₁ : l ≠ a) (h₂ : l ≠ b) (h₃ : canEnd k a l) :
        balance k x a l ≠ 0 := fun hz => (hl l h₁ h₂).not_gt (hna l h₃ hz)
    exact ⟨⟨ha,hb⟩,hc,fun l h₁ h₂ h₃ => (interior_nonpos hx hi hl' hn l h₁ h₂).lt_of_ne
      (hn l h₁ h₂ h₃)⟩
  rintro ⟨hs,hb,hn⟩
  refine ⟨lt_of_not_ge fun h => ?_,last_precludes_full hx hi hij hl' hs hb
    (fun l h₁ h₂ h₃ => (hn l h₁ h₂ h₃).ne)⟩
  obtain ⟨l,hs',hz,hle⟩ := (stop_le hx ht ht1).mp h i hs.1
  have hli : l ≠ i := by
    rintro rfl
    rw [show arc k x l l = 1 by simp [arc]] at hle
    exact ht1.not_ge hle
  exact (hn l hli (by rintro rfl; exact hlong.not_ge hle) hs').ne hz

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
