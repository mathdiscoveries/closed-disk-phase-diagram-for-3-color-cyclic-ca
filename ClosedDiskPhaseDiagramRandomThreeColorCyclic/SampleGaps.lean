/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BinaryGap
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Valley

/-! # Comparing weak and strict records under irregular sampling -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


/-- Subtracting the index breaks ties in favor of the earliest occurrence
of a level in an integer walk with positive displacement over m steps. -/
def tilted (m : ℕ) (h : ℤ → ℤ) (i : ℤ) := ((m:ℤ)+1)*h i - i

variable {m n : ℕ} {w : ℤ} {h t : ℤ → ℤ}

theorem tilt_period (hp : ∀ i, h (i+m) = h i + w) (i : ℤ) :
    tilted m h (i+m) = tilted m h i + (((m:ℤ)+1)*w-m) := by
  rw [tilted,tilted,hp]
  ring

theorem tilt_strict (hm : 0 < m) (hw : 0 < w) (hp : ∀ i, h (i+m) = h i + w) (i : ℤ) :
    i ∈ records (tilted m h) ↔ ∀ j < i, h j < h i := by
  constructor
  · intro hi j hj
    have he := hi j hj.le
    unfold tilted at he
    by_contra! hh
    have hu := mul_le_mul_of_nonneg_left hh (show 0 ≤ (m:ℤ)+1 by omega)
    omega
  intro hi j hj
  obtain ⟨a,hl,ha,hb⟩ := past_max hm (show 0 ≤ ((m:ℤ)+1)*w-m by nlinarith) (tilt_period hp) i
  apply (hb j hj).trans
  obtain hlt|rfl := ha.lt_or_eq
  · have he := mul_le_mul_of_nonneg_left (show h a + 1 ≤ h i from hi a hlt)
      (show 0 ≤ (m:ℤ)+1 by omega)
    unfold tilted
    linarith
  exact le_rfl

theorem sample_bracket (ht : StrictMono t) (u : ℤ) :
    ∃ i, t i ≤ u ∧ u < t (i+1) := by
  have hd (i j : ℤ) (hij : i ≤ j) : t i + (j-i) ≤ t j := by
    suffices ∀ k : ℕ, t i + k ≤ t (i+k) by
      simpa [Int.toNat_of_nonneg (sub_nonneg.mpr hij)] using this (j-i).toNat
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [← add_assoc i]
      have := ht (show i+k < i+k+1 by omega)
      omega
  obtain ⟨i,hi,hg⟩ := Int.exists_greatest_of_bdd (P := fun i => t i ≤ u)
    ⟨max 0 (u-t 0),fun j hj => by
      by_cases h : 0 ≤ j
      · have := hd 0 j h
        omega
      omega⟩ ⟨min 0 (u-t 0),by have := hd _ 0 (min_le_left 0 (u-t 0)); omega⟩
  exact ⟨i,hi,lt_of_not_ge fun he => (show i < i+1 by omega).not_ge (hg _ he)⟩

variable [NeZero n] {x : Fin n → Fin 3} {c : ℤ}
  (ht : StrictMono t) (he : ∀ i, height x (t i) = 3*h i + c)
  (hb : ∀ i u, t i ≤ u → u < t (i+1) → height x u ≤ 3*h i + c + 2)
include ht he hb

theorem sample_lower (hn : 3 ≤ n) {i j : ℤ} (_hij : i < j)
    (hi : i ∈ records h) (hno : ∀ k ∈ Set.Ioo i j, k ∉ records h) :
    t j - t (i+1) ≤ 2 * (tau x:ℤ) := by
  have peak (k : ℤ) (hk : i < k) (hj : k < j) : h k < h i := by
    by_contra! hle
    obtain ⟨b,hr,hm⟩ := Finset.exists_max_image (Finset.Ioc i k) h
      ⟨k,Finset.mem_Ioc.mpr ⟨hk,le_rfl⟩⟩
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hr
    apply hno b ⟨h₁,h₂.trans_lt hj⟩
    intro a ha
    rcases le_or_gt a i with hai|hai
    · exact (hi a hai).trans (hle.trans (hm k (Finset.mem_Ioc.mpr ⟨hk,le_rfl⟩)))
    exact hm a (Finset.mem_Ioc.mpr ⟨hai,ha.trans h₂⟩)
  suffices (t j - t (i+1)).toNat ≤ 2*tau x by omega
  apply valley_time hn
  refine ⟨t (i+1),?_⟩
  intro u hu hu' hrec
  obtain ⟨k,hl,hr⟩ := sample_bracket ht u
  have hk := ht.lt_iff_lt.mp (hu.trans_lt hr)
  have hj := ht.lt_iff_lt.mp (show t k < t j by omega)
  have hl' := peak k (by omega) hj
  have hh := hrec (t i) ((ht (show i < i+1 by omega)).le.trans hu)
  rw [he] at hh
  have := hb k u hl hr
  omega

theorem sample_upper (hm : 0 < m) (hw : 0 < w) (hp : ∀ i, h (i+m) = h i+w) :
    ∃ i j, (j-i).toNat ∈ recordGaps (tilted m h) ∧ i < j ∧
      (↑(sSup (recordGaps (height x))) : ℤ) ≤ t j - t i := by
  have strict (i : ℤ) (hi : i ∈ records (tilted m h)) : t i ∈ records (height x) := by
    intro u hu
    rcases hu.lt_or_eq with hu|rfl
    · obtain ⟨k,hl,hr⟩ := sample_bracket ht u
      have hh := (tilt_strict hm hw hp i).mp hi k (ht.lt_iff_lt.mp (hl.trans_lt hu))
      rw [he]
      have := hb k u hl hr
      omega
    exact le_rfl
  obtain ⟨_,a,_,_,hno⟩ := (gap_max (NeZero.pos n) (abs_nonneg _) (height_period x)).1.1
  obtain ⟨k,hl,hr⟩ := sample_bracket ht a
  obtain ⟨i,j,hi,hj,_,hjr,_,_,hg⟩ :=
    around hm (show 0 ≤ ((m:ℤ)+1)*w-m by nlinarith) (tilt_period hp) k
  have h₁ := (ht.monotone hi).trans hl
  have h₂ := hr.trans_le (ht.monotone (show k+1 ≤ j by omega))
  refine ⟨i,j,hg,hi.trans_lt hj,?_⟩
  by_contra! hlt
  exact hno (t j) ⟨h₂,by omega⟩ (strict j hjr)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
