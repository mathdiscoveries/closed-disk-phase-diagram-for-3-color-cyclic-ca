/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SampleGaps

/-! # Scaled comparison by weak and strict records of an embedded walk -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


open Fin.CommRing
variable {n m : ℕ} [NeZero n] {x : Fin n → Fin 3} {h t : ℤ → ℤ} {w c : ℤ}

/-- Before a change in the sampled height, intermediate visits to the
same color are allowed. The lift cannot reach either neighboring level
of that color without such a visit. -/
theorem level_band {a b : ℤ}
    (hc : ∀ j, a ≤ j → j < b → oriented x j = oriented x a → height x j = height x a)
    (u : ℤ) (ha : a ≤ u) (hu : u < b) :
    height x a - 2 ≤ height x u ∧ height x u ≤ height x a + 2 := by
  suffices ∀ k : ℕ, a+k < b →
      height x a - 2 ≤ height x (a+k) ∧ height x (a+k) ≤ height x a + 2 by
    simpa [Int.toNat_of_nonneg (sub_nonneg.mpr ha)] using
      this (u-a).toNat (by omega)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [← add_assoc]
    intro hk
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have h₃ := height_lip x (a+k)
    by_contra! h
    have he : height x (a+k+1) = height x a + 3 ∨
        height x (a+k+1) = height x a - 3 := by omega
    have hx : oriented x (↑(a+k+1:ℤ)) = oriented x a := by
      rw [← height_cast,← height_cast]
      rcases he with he|he <;> rw [he] <;> simp [show (3:Fin 3) = 0 by decide]
    have := hc _ (by omega) hk hx
    omega

theorem sampled_step (ht : StrictMono t) (he : ∀ i, height x (t i) = 3*h i + c)
    (hc : ∀ i u, t i ≤ u → u < t (i+1) → oriented x u = oriented x (t i) →
      height x u = height x (t i)) (hd : ∀ i, h (i+1) ≠ h i) (i : ℤ) :
    h (i+1) = h i - 1 ∨ h (i+1) = h i + 1 := by
  have hh := ht (show i < i+1 by omega)
  have hb := level_band (hc i) (t (i+1)-1) (by omega) (by omega)
  have hl := height_lip x (t (i+1)-1)
  rw [sub_add_cancel,he] at hl
  rw [he i] at hb
  have := hd i
  omega

/-- The clock error controls every sampled interval of at most one lap.
The lower bound loses one sampled step because records can occur inside
the first holding interval. -/
theorem sample_scale (hn : 3 ≤ n) (hm : 0 < m) (hw : 0 < w) (hp : ∀ i, h (i+m) = h i+w)
    (ht : StrictMono t) (he : ∀ i, height x (t i) = 3*h i + c)
    (hc : ∀ i u, t i ≤ u → u < t (i+1) → oriented x u = oriented x (t i) →
      height x u = height x (t i))
    {ε : ℝ} (htime : ∀ i j : ℤ, i ≤ j → j ≤ i+m →
      |((t j:ℝ)-t i)/n - ((j:ℝ)-i)/m| ≤ ε) :
    (↑(sSup (recordGaps h)) : ℝ) / m ≤ (scaled x).val + ε + 1/m ∧
    (scaled x).val ≤ (↑(sSup (recordGaps (tilted m h))) : ℝ) / m + ε := by
  have hb (i u : ℤ) (hl : t i ≤ u) (hr : u < t (i+1)) :
      height x u ≤ 3*h i + c + 2 := by
    simpa only [he i] using (level_band (hc i) u hl hr).2
  have hn' : 0 < (n:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := by positivity
  constructor
  · obtain ⟨⟨⟨hd,i,hi,_,hno⟩,_⟩,hu⟩ := gap_max hm hw.le hp
    let d := sSup (recordGaps h)
    let j := i+(d:ℤ)
    have hj : i < j := by unfold j d; omega
    have hl := sample_lower ht he hb hn hj hi hno
    have htime' := (abs_le.mp (htime (i+1) j (by omega) (by unfold j d; omega))).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,heq⟩ := deterministic_transient n hn x
    rw [heq]
    have hle : ((t j:ℝ)-t (i+1))/n ≤ 2*(tau x:ℝ)/n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hl) hn'.le
    unfold j d at htime' hle
    push_cast at htime' hle
    rw [show (i:ℝ) + (↑(sSup (recordGaps h)):ℝ) - (i+1) =
      (↑(sSup (recordGaps h)):ℝ)-1 by ring, sub_div (↑(sSup (recordGaps h)):ℝ)] at htime'
    linarith only [htime',hle]
  obtain ⟨i,j,hg,hij,hsize⟩ := sample_upper ht he hb hm hw hp
  have hu := gap_bound hm (tilt_period hp) _ hg
  have htime' := (abs_le.mp (htime i j hij.le (by omega))).2
  have hv := (gap_max hm (show 0 ≤ ((m:ℤ)+1)*w-m by nlinarith) (tilt_period hp)).1.2 hg
  have h₁ : (↑(sSup (recordGaps (height x))) : ℝ)/n ≤ ((t j:ℝ)-t i)/n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hsize) hn'.le
  have h₂ : ((j:ℝ)-i)/m ≤ (↑(sSup (recordGaps (tilted m h))) : ℝ)/m := by
    apply div_le_div_of_nonneg_right _ hm'.le
    exact_mod_cast (show j-i ≤ (↑(sSup (recordGaps (tilted m h))) : ℤ) by omega)
  linarith [(gap_scale hn x).1]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
