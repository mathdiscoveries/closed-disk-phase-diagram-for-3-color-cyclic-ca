/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ForestRecords
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ScreenBound

/-! # Counting the distinct choices of the origin in a first passage -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Real Finset

variable {n : ℕ} [NeZero n] {a : ℕ} {s t : List DyckWord}

theorem root_sum (hs : s ∈ forests n) (a : ℕ) :
    0 < ∑ i, increments (rotateBits n (encode s) a) i := by
  have he := mem_forests.mp hs
  have hh := reads_end (rotate_reads (a := a) he)
  rw [he,walk_period,encode_rise] at hh
  have hp : 0 < s.length := by
    cases s with
    | nil => simp [encode,NeZero.ne' n] at he
    | cons => simp
  omega

theorem offset_bound (hs : s ∈ forests n) (ha : a < firstSize s)
    {b : ℕ} (hb : ∀ j < -(b:ℤ),
      walkPath (increments (rotateBits n (encode s) a)) j <
      walkPath (increments (rotateBits n (encode s) a)) (-(b:ℤ))) : a ≤ b := by
  by_contra! hh
  have he := mem_forests.mp hs
  have ht := hb (-(a:ℤ)) (by omega)
  cases s with
  | nil => simp [firstSize] at ha
  | cons d s =>
    simp [firstSize] at ha
    have hr := rotate_reads (a := a) he
    rw [encode_cons] at hr
    exact ht.not_ge (first_below (reads_split hr).1 (by omega) (by omega))

theorem root_unique {b : ℕ} (hs : s ∈ forests n) (ht : t ∈ forests n)
    (ha : a < firstSize s) (hb : b < firstSize t)
    (he : rotateBits n (encode s) a = rotateBits n (encode t) b) :
    a = b ∧ s = t := by
  have h₁ := high_start (NeZero.pos n) (root_sum hs a) (walk_period _)
    (mem_forests.mp hs) (rotate_reads (a := a) (mem_forests.mp hs))
  have h₂ := high_start (NeZero.pos n) (root_sum ht b) (walk_period _)
    (mem_forests.mp ht) (rotate_reads (a := b) (mem_forests.mp ht))
  rw [he] at h₁
  rw [← he] at h₂
  have hh := le_antisymm (offset_bound hs ha h₂) (offset_bound ht hb h₁)
  subst b
  exact ⟨rfl,encode_inj (rotate_injective (mem_forests.mp hs) (mem_forests.mp ht) he)⟩

theorem forced {U : Set TimePoint} {ε η : ℝ} (hs : s ∈ forests n)
    (ha : screen U η 0 0 (1/n) s) (he : 8*ε + 1/n ≤ η) (a : ℕ) :
    rotateBits n (encode s) a ∈ forcingWords n ε U := by
  have hw := root_sum hs a
  have hr := rotate_reads (a := a) (mem_forests.mp hs)
  refine mem_filter.mpr ⟨mem_univ _,hw,fun t hl hu => ha t ?_ ?_ ?_⟩
  · have hp : 0 ≤ (↑(sSup (recordGaps (walkPath
        (increments (rotateBits n (encode s) a))))) : ℝ)/n := by positivity
    linarith
  · intro l v r hm
    have hh := nested_weak (NeZero.pos n) hw (walk_period _) hr hm
    have ht := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hh)
      (Nat.cast_nonneg (α := ℝ) n)
    rw [one_div,inv_mul_eq_div]
    linarith
  obtain ⟨d,hd,hh⟩ := strict_block (NeZero.pos n) hw (walk_period _) (mem_forests.mp hs) hr
  refine Or.inr ⟨d,hd,?_⟩
  have ht := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hh)
    (Nat.cast_nonneg (α := ℝ) n)
  rw [one_div,inv_mul_eq_div]
  have : (0:ℝ) ≤ 1/n := by positivity
  linarith

theorem root_count (n : ℕ) [NeZero n] (U : Set TimePoint) {ε η : ℝ}
    (he : 8*ε + 1/n ≤ η) :
    scale 0 n * pool 0 n (screen U η 0 0 (1/n)) ≤ (forcingWords n ε U).card / (2:ℝ)^n := by
  let P := screen U η 0 0 (1/n)
  have hp := forest_average n (fun s => if P s then factor 0 s.length else 0)
    (by intro s t h; unfold P; simp only [screen_perm U η 0 0 (1/n) s t h,h.length_eq])
  have ht : (n:ℝ) * pool 0 n P =
      ∑ s ∈ (forests n).filter P, ∑ _a ∈ range (firstSize s), (1:ℝ) := by
    rw [pool,hp,sum_filter]
    refine sum_congr rfl fun s hs => ?_
    by_cases h : P s
    · rw [ite_eq_left h,ite_eq_left h,factor,sum_const,card_range,nsmul_eq_mul,mul_one]
      have hne : s.length ≠ 0 := by
        intro hz
        rw [List.length_eq_zero_iff.mp hz] at hs
        simp [encode,NeZero.ne' n] at hs
      field_simp
    rw [ite_eq_right h,ite_eq_right h,mul_zero]
  rw [scale,pow_zero,one_mul,div_mul_eq_mul_div,ht]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [sum_sigma',← mul_one ((forcingWords n ε U).card:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum_of_injOn (fun p => rotateBits n (encode p.1) p.2)
    ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => zero_le_one)
  · rintro ⟨s,a⟩ hs ⟨t,b⟩ ht' h
    simp only [mem_coe,mem_sigma,mem_range,mem_filter] at hs ht'
    obtain ⟨rfl,rfl⟩ := root_unique hs.1.1 ht'.1.1 hs.2 ht'.2 h
    rfl
  intro b hb
  obtain ⟨⟨s,a⟩,hs,rfl⟩ := mem_image.mp hb
  simp only [mem_sigma,mem_filter] at hs
  exact forced hs.1.1 hs.1.2 he _

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
