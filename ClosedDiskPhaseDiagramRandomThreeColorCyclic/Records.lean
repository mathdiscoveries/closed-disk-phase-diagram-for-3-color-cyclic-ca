/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Definitions

/-! # Weak records, inter-record intervals and first returns -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

variable {h : ℤ → ℤ} {n : ℕ} {w : ℤ} (hn : 0 < n) (hw : 0 ≤ w)
  (hp : ∀ i, h (i+n) = h i + w)

include hp in
theorem shift_record (i : ℤ) : i+n ∈ records h ↔ i ∈ records h := by
  constructor
  · intro hr j hj
    have := hr (j+n) (by omega)
    rw [hp, hp] at this
    omega
  · intro hr j hj
    have := hr (j-n) (by omega)
    rw [hp, ← sub_add_cancel j (n:ℤ), hp]
    omega

include hn hw hp

/-- One period suffices to attain the running maximum. -/
theorem past_max (j : ℤ) : ∃ a, j-n < a ∧ a ≤ j ∧ ∀ k ≤ j, h k ≤ h a := by
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image (Finset.Ioc (j-n) j) h
    ⟨j, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_Ioc.mp ha
  refine ⟨a, ha₁, ha₂, ?_⟩
  intro k hk
  obtain ⟨r, ⟨hr, he⟩, hg⟩ := Int.exists_greatest_of_bdd
    (P := fun r => r ≤ j ∧ h k ≤ h r) ⟨j, fun _ h' => h'.1⟩ ⟨k, hk, le_rfl⟩
  apply he.trans (hm r (Finset.mem_Ioc.mpr ⟨?_, hr⟩))
  by_contra! hle
  have := hg (r+n) ⟨by omega, by rw [hp]; omega⟩
  omega

/-- The interval containing a site, with its left endpoint included. -/
theorem around (j : ℤ) : ∃ a b, a ≤ j ∧ j < b ∧ a ∈ records h ∧ b ∈ records h ∧
    (∀ k ∈ Set.Ioo a b, k ∉ records h) ∧ (∀ k ≤ j, h k ≤ h a) ∧
    (b-a).toNat ∈ recordGaps h := by
  obtain ⟨u, hu, hu', hm⟩ := past_max hn hw hp j
  have hur : u ∈ records h := fun k hk => hm k (hk.trans hu')
  obtain ⟨a, ⟨ha, ar⟩, al⟩ := Int.exists_greatest_of_bdd
    (P := fun r => r ≤ j ∧ r ∈ records h) ⟨j, fun _ h' => h'.1⟩ ⟨u, hu', hur⟩
  obtain ⟨b, ⟨hb, br⟩, bl⟩ := Int.exists_least_of_bdd
    (P := fun r => j < r ∧ r ∈ records h) ⟨j, fun _ h' => h'.1.le⟩
    ⟨u+n, by omega, (shift_record hp u).mpr hur⟩
  have none : ∀ k ∈ Set.Ioo a b, k ∉ records h := by
    rintro k ⟨ha', hb'⟩ kr
    by_cases hkj : k ≤ j
    · exact ha'.not_ge (al k ⟨hkj, kr⟩)
    exact hb'.not_ge (bl k ⟨by omega, kr⟩)
  refine ⟨a,b,ha,hb,ar,br,none,fun k hk => (hm k hk).trans (ar u (al u ⟨hu',hur⟩)),
    by omega, a, ar, ?_⟩
  rw [show a + ((b-a).toNat:ℤ) = b by omega]
  exact ⟨br, none⟩

omit hw in
theorem gap_bound : ∀ r ∈ recordGaps h, r ≤ n := by
  rintro r ⟨_, a, ha, _, he⟩
  by_contra! hlt
  exact he (a+n) ⟨by omega, by omega⟩ ((shift_record hp a).mpr ha)

theorem gap_max : IsGreatest (recordGaps h) (sSup (recordGaps h)) ∧
    sSup (recordGaps h) ≤ n := by
  obtain ⟨a,b,_,_,_,_,_,_,hg⟩ := around hn hw hp 0
  have hb : BddAbove (recordGaps h) := ⟨n, fun {_} => gap_bound hn hp _⟩
  have hm := Nat.sSup_mem (show (recordGaps h).Nonempty from ⟨_,hg⟩) hb
  exact ⟨⟨hm, fun _ hr => le_csSup hb hr⟩, gap_bound hn hp _ hm⟩

variable (hs : ∀ i, h i - 1 ≤ h (i+1) ∧ h (i+1) ≤ h i + 1)
include hs

/-- The first crossing from below hits the starting height exactly. -/
theorem down_return (i : ℤ) (hd : h (i+1) = h i - 1) :
    IsLeast {r : ℕ | 0 < r ∧ h (i+r) = h i} (firstReturn h i) ∧
    firstReturn h i ≤ sSup (recordGaps h) := by
  obtain ⟨a,b,ha,hb,_,br,_,_,hg⟩ := around hn hw hp i
  obtain ⟨k, ⟨hk, he⟩, hl⟩ := Int.exists_least_of_bdd
    (P := fun k => i < k ∧ h i ≤ h k) ⟨i, fun _ h' => h'.1.le⟩ ⟨b,hb,br i hb.le⟩
  have hki : i+1 < k := by
    by_contra! h'
    rw [show k = i+1 by omega] at he; omega
  have eq : h k = h i := by
    have hlt : h (k-1) < h i := by
      by_contra! h'
      have := hl (k-1) ⟨by omega,h'⟩
      omega
    have := (hs (k-1)).2
    rw [sub_add_cancel] at this
    omega
  have hr : (k-i).toNat ∈ {r : ℕ | 0 < r ∧ h (i+r) = h i} :=
    ⟨by omega, by rw [show i + ((k-i).toNat:ℤ) = k by omega, eq]⟩
  refine ⟨⟨Nat.sInf_mem ⟨_,hr⟩, fun _ hr' => Nat.sInf_le hr'⟩, ?_⟩
  apply (Nat.sInf_le hr).trans
  apply le_trans _ ((gap_max hn hw hp).1.2 hg)
  have := hl b ⟨hb,br i hb.le⟩
  omega

/-- Each nontrivial inter-record interval is a complete excursion. -/
theorem return_max :
    IsGreatest (insert 0 {r : ℕ | ∃ i : ℤ, h (i+1) = h i - 1 ∧ firstReturn h i = r})
      (longestReturn h) ∧ sSup (recordGaps h) / 2 = longestReturn h / 2 := by
  let S := {r : ℕ | ∃ i : ℤ, h (i+1) = h i - 1 ∧ firstReturn h i = r}
  let g := sSup (recordGaps h)
  have hb : g ∈ upperBounds S := by
    rintro r ⟨i,hd,rfl⟩
    exact (down_return hn hw hp hs i hd).2
  have hg : IsGreatest (insert 0 S) (longestReturn h) := by
    change IsGreatest (insert 0 S) (sSup S)
    refine ⟨?_, ?_⟩
    · rcases S.eq_empty_or_nonempty with he|he
      · simp [he]
      exact Set.mem_insert_of_mem _ (Nat.sSup_mem he ⟨g,hb⟩)
    rintro r (rfl|hr)
    · exact Nat.zero_le _
    exact le_csSup ⟨g,hb⟩ hr
  refine ⟨hg, ?_⟩
  have hle : longestReturn h ≤ g := by
    rcases hg.1 with he|he
    · exact he.le.trans (Nat.zero_le _)
    exact hb he
  change g / 2 = _
  by_cases hgg : 2 ≤ g
  · obtain ⟨_,a,ha,hr,hnr⟩ := (gap_max hn hw hp).1.1
    change a + (g:ℤ) ∈ records h at hr
    change ∀ j ∈ Set.Ioo a (a+(g:ℤ)), j ∉ records h at hnr
    have low (j : ℤ) (haj : a < j) (hja : j < a+g) : h j < h a := by
      by_contra! he
      obtain ⟨u,_,hu,hm⟩ := past_max hn hw hp j
      have ur : u ∈ records h := fun k hk => hm k (hk.trans hu)
      by_cases hua : a < u
      · exact hnr u ⟨hua, by omega⟩ ur
      have h' := ha u (by omega)
      exact hnr j ⟨haj,hja⟩ (fun k hk => (hm k hk).trans (h'.trans he))
    have hd : h (a+1) = h a - 1 := by
      have := low (a+1) (by omega) (by omega)
      have := (hs a).1
      omega
    have he := (down_return hn hw hp hs a hd).1.1
    obtain ⟨hpos,heq⟩ := he
    have hge : g ≤ firstReturn h a := by
      by_contra! hlt
      have := low (a+firstReturn h a) (by omega) (by omega)
      omega
    have h' : firstReturn h a ≤ longestReturn h :=
      hg.2 (Set.mem_insert_of_mem _ ⟨a,hd,rfl⟩)
    omega
  omega

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
