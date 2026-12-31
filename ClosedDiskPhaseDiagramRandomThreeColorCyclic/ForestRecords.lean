/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ReadWalk

/-! # Record times at block boundaries and gaps inside nested excursions -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Real Finset

variable {n : ℕ} {u w : ℤ} {h : ℤ → ℤ} {s : List DyckWord}

theorem first_below {d : DyckWord} (hr : reads h u (block d))
    {j : ℤ} (hj : u ≤ j) (hj' : j < u+(block d).length) : h j ≤ h u := by
  have he := hr (j-u).toNat (by omega)
  rw [show u+↑(j-u).toNat = j by omega] at he
  rw [he]
  exact add_le_of_nonpos_right (block_before d (by omega))

theorem high_end (hr : reads h u (encode s))
    {j : ℤ} (hj : u ≤ j) (hj' : j < u+(encode s).length) :
    h j < h (u+(encode s).length) := by
  induction s generalizing u with
  | nil => simp [encode] at hj'; omega
  | cons d s ih =>
    rw [encode_cons] at hr
    obtain ⟨ha,hb⟩ := reads_split hr
    rw [encode_cons,List.length_append,Nat.cast_add,← add_assoc] at hj' ⊢
    obtain hlt|hle := lt_or_ge j (u+(block d).length)
    · rw [reads_end hb,encode_rise,reads_end ha,block_rise]
      have := first_below ha hj hlt
      omega
    exact ih hb hle hj'

theorem high_start (hn : 0 < n) (hw : 0 < w) (hp : ∀ i, h (i+n) = h i+w)
    (hs : (encode s).length = n) (hr : reads h u (encode s)) :
    ∀ j < u, h j < h u := by
  obtain ⟨a,ha,ha',hm⟩ := past_max hn hw.le hp (u+n-1)
  have hh := high_end hr (j := a) (by omega) (by omega)
  rw [hs,hp] at hh
  intro j hj
  have he := hm (j+n) (by omega)
  rw [hp] at he
  omega

theorem next_high (hr : reads h u (encode s)) (hu : ∀ j < u, h j < h u)
    {j : ℤ} (hj : u ≤ j) (hj' : j < u+(encode s).length) :
    ∃ d ∈ s, ∃ b, j < b ∧ b ≤ j+(block d).length ∧ ∀ i < b, h i < h b := by
  induction s generalizing u with
  | nil => simp [encode] at hj'; omega
  | cons d s ih =>
    rw [encode_cons] at hr
    obtain ⟨ha,hb⟩ := reads_split hr
    rw [encode_cons,List.length_append,Nat.cast_add,← add_assoc] at hj'
    have hn : ∀ i < u+(block d).length, h i < h (u+(block d).length) := by
      intro i hi
      rw [reads_end ha,block_rise]
      obtain hlt|hle := lt_or_ge i u
      · exact (hu i hlt).trans (by omega)
      exact (first_below ha hle hi).trans_lt (by omega)
    obtain hlt|hle := lt_or_ge j (u+(block d).length)
    · exact ⟨d,List.mem_cons_self,_,hlt,by omega,hn⟩
    obtain ⟨e,he,hh⟩ := ih hb hn hle hj'
    exact ⟨e,List.mem_cons_of_mem _ he,hh⟩

theorem nested_weak (hn : 0 < n) (hw : 0 < w) (hp : ∀ i, h (i+n) = h i+w)
    (hr : reads h u (encode s)) {l v r : DyckWord} (hm : l+(v.nest+r) ∈ s) :
    v.nest.toList.length ≤ sSup (recordGaps h) := by
  obtain ⟨a,ha⟩ := reads_middle hr hm
  obtain ⟨b,c,hb,hc,_,hrec,_,_,hg⟩ := around hn hw.le hp a
  refine le_trans ?_ ((gap_max hn hw.le hp).1.2 hg)
  by_contra! hlt
  have hi : (c-a).toNat < v.nest.toList.length := by omega
  have hh := ha (c-a).toNat (by rw [List.length_map]; omega)
  rw [show a+↑(c-a).toNat = c by omega,← List.map_take,rise_map] at hh
  have := (DyckWord.IsNested.nest (p := v)).2 (by omega) hi
  have := hrec a hc.le
  omega

theorem strict_block (hn : 0 < n) (hw : 0 < w) (hp : ∀ i, h (i+n) = h i+w)
    (hs : (encode s).length = n) (hr : reads h u (encode s)) :
    ∃ d ∈ s, sSup (recordGaps (tilted n h)) ≤ (block d).length := by
  have ht := tilt_period hp
  obtain ⟨_,a,_,_,he⟩ := (gap_max hn (by nlinarith) ht).1.1
  have per : Function.Periodic (fun j => j ∈ records (tilted n h)) (n:ℤ) :=
    fun i => propext (shift_record ht i)
  obtain ⟨z,⟨hz,hz'⟩,_⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < (n:ℤ)) a u
  obtain ⟨d,hd,b,hb,hb',hb''⟩ := next_high hr (high_start hn hw hp hs hr) hz (by rwa [hs])
  refine ⟨d,hd,?_⟩
  by_contra! hl
  have hh := (tilt_strict hn hw hp b).mpr hb''
  have hz'' := per.zsmul z (b-z • (n:ℤ))
  rw [sub_add_cancel] at hz''
  exact he (b-z • (n:ℤ)) ⟨by omega,by omega⟩ (hz'' ▸ hh)

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
