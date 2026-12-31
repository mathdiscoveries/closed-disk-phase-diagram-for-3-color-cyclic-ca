/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Wave

/-! # Periodicity begins when every window reaches a weak record -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing

variable {n : ℕ} [NeZero n] (x : Fin n → Fin 3)

theorem window_full (t : ℕ) (ht : sSup (recordGaps (height x)) / 2 ≤ t) (j k : ℤ)
    (hk : k ≤ j) : height x k ≤ wave (height x) t (j-t) := by
  obtain ⟨a,b,ha,hb,_,_,_,hm,hg⟩ := around (NeZero.pos n) (abs_nonneg _) (height_period x) j
  have := (gap_max (NeZero.pos n) (abs_nonneg _) (height_period x)).1.2 hg
  exact (hm k hk).trans (le_wave _ _ _ _ (by omega) (by omega))

theorem window_repeat (t : ℕ) (ht : sSup (recordGaps (height x)) / 2 ≤ t) :
    step^[t+n] x = step^[t] x := by
  apply (oriented_repeat x _ _).mp
  funext i
  let j : ℤ := (i.val : ℤ) + t
  have h₁ : ((j-(t+n:ℕ) : ℤ) : Fin n) = i := by
    simp [j, ← sub_sub]
  have h₂ : ((j-t : ℤ) : Fin n) = i := by simp [j]
  have he : wave (height x) (t+n) (j-(t+n:ℕ)) = wave (height x) t (j-t) := by
    apply le_antisymm
    · obtain ⟨k,_,hk,he⟩ := wave_attained (height x) (t+n) (j-(t+n:ℕ))
      rw [he]
      exact window_full x t ht j k (by omega)
    obtain ⟨k,_,hk,he⟩ := wave_attained (height x) t (j-t)
    rw [he]
    exact window_full x (t+n) (by omega) j k (by omega)
  have := congrArg (fun z : ℤ => (z : Fin 3)) he
  simpa only [wave_color, h₁, h₂] using this

/-- A common right endpoint that is a record fixes the additive constant. -/
theorem window_pin (t : ℕ) (a : ℤ) (ha : a ∈ records (height x)) :
    wave (height x) t (a-t) = height x a := by
  refine le_antisymm ?_ (le_wave _ _ _ _ (by omega) (by omega))
  obtain ⟨k,_,hk,he⟩ := wave_attained (height x) t (a-t)
  rw [he]
  exact ha k (by omega)

theorem window_rigid (t s : ℕ) (he : step^[t+s] x = step^[t] x) (a : ℤ)
    (ha : a ∈ records (height x)) (j : ℤ) :
    wave (height x) t (j-t) = wave (height x) (t+s*n) (j-(t+s*n:ℕ)) := by
  let u := t+s*n
  have he' : step^[u] (oriented x) = step^[t] (oriented x) := by
    apply (oriented_repeat x _ _).mpr
    rw [add_comm t s, Function.iterate_add_apply] at he
    unfold u
    rw [add_comm, Function.iterate_add_apply, Function.iterate_mul]
    exact Function.iterate_fixed he n
  have hc (i : ℤ) :
      (wave (height x) t (i-t) : Fin 3) = (wave (height x) u (i-u) : Fin 3) := by
    rw [wave_color, wave_color, he']
    simp [u]
  let P := fun i : ℤ => wave (height x) t (i-t) = wave (height x) u (i-u)
  have hp : P a := (window_pin x t a ha).trans (window_pin x u a ha).symm
  have hs (i : ℤ) : P (i+1) ↔ P i := by
    have h' := hc (i+1)
    unfold P
    rw [show i+1-(t:ℤ) = i-t+1 by omega, show i+1-(u:ℤ) = i-u+1 by omega] at h' ⊢
    have := equal_slope (wave_lip (height_lip x) t (i-t)) (wave_lip (height_lip x) u (i-u))
      (hc i) h'
    omega
  have h' := all_int_of_step (P := fun k => P (a+k)) (by simpa using hp)
    (fun k => by rw [← add_assoc]; exact hs _) (j-a)
  simpa only [add_sub_cancel] using h'

theorem repeat_lower (t s : ℕ) (hs : 0 < s) (he : step^[t+s] x = step^[t] x) :
    sSup (recordGaps (height x)) / 2 ≤ t := by
  let g := sSup (recordGaps (height x))
  obtain ⟨⟨⟨_,a,ha,_,hnr⟩,_⟩,hgn⟩ := gap_max (NeZero.pos n) (abs_nonneg _) (height_period x)
  change ∀ k ∈ Set.Ioo a (a+(g:ℤ)), k ∉ records (height x) at hnr
  let j := a + (g:ℤ) - 1
  have hu : g / 2 ≤ t+s*n := by
    have := Nat.le_mul_of_pos_left n hs
    change g ≤ n at hgn
    omega
  obtain ⟨k,hl,hr,hk⟩ := wave_attained (height x) t (j-t)
  have hkr : k ∈ records (height x) := by
    intro i hi
    rw [← hk, window_rigid x t s he a ha]
    exact window_full x _ hu j i (by omega)
  change g / 2 ≤ t
  by_contra! hlt
  exact hnr k ⟨by omega, by omega⟩ hkr

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

/-- Theorem 1. Exact deterministic formulas, including existence of the
transient, record gap maximum and first returns, and the scaling bound. -/
theorem deterministic_transient (n : ℕ) [NeZero n] (hn : 3 ≤ n) (x : Fin n → Fin 3) :
    let h := height x
    IsLeast {t : ℕ | ∃ s : ℕ, 0 < s ∧ step^[t+s] x = step^[t] x} (tau x) ∧
    3 ∣ winding x ∧ winding (oriented x) = |winding x| ∧
    (∀ i : ℤ, h (i+1) - h i = edge (oriented x) (Fin.ofNat n (i % (n : ℤ)).toNat)) ∧
    (∀ i : ℤ, h (i+n) = h i + |winding x|) ∧
    (records h).Nonempty ∧
    (∀ i : ℤ, i + n ∈ records h ↔ i ∈ records h) ∧
    IsGreatest (recordGaps h) (sSup (recordGaps h)) ∧
    (∀ i : ℤ, h (i+1) = h i - 1 →
      IsLeast {r : ℕ | 0 < r ∧ h (i+r) = h i} (firstReturn h i) ∧ firstReturn h i ≤ n) ∧
    IsGreatest (insert 0 {r : ℕ | ∃ i : ℤ, h (i+1) = h i - 1 ∧ firstReturn h i = r})
      (longestReturn h) ∧
    tau x = sSup (recordGaps h) / 2 ∧ tau x = longestReturn h / 2 ∧
    2 * tau x ≤ n ∧ (scaled x : ℝ) = 2 * (tau x : ℝ) / n := by
  let g := sSup (recordGaps (height x))
  have hpos : 0 < n := by omega
  have hp := height_period x
  have hw := abs_nonneg (winding x)
  obtain ⟨hg,hgn⟩ := gap_max hpos hw hp
  obtain ⟨hr,he⟩ := return_max hpos hw hp (height_lip x)
  have hx : g / 2 ∈ {t : ℕ | ∃ s : ℕ, 0 < s ∧ step^[t+s] x = step^[t] x} :=
    ⟨n,hpos,window_repeat x _ le_rfl⟩
  have hl : IsLeast {t : ℕ | ∃ s : ℕ, 0 < s ∧ step^[t+s] x = step^[t] x} (tau x) :=
    ⟨Nat.sInf_mem ⟨_,hx⟩, fun _ ht => Nat.sInf_le ht⟩
  have ht : tau x = g / 2 := by
    obtain ⟨s, hs, h'⟩ := hl.1
    exact le_antisymm (hl.2 hx) (repeat_lower x _ s hs h')
  have hb : 2 * tau x ≤ n := by change g ≤ n at hgn; omega
  refine ⟨hl, winding_three x, winding_orient x, fun i => by rw [site_cast, height_step],
    hp, ?_, shift_record hp, hg, ?_, hr, ht, ht.trans he, hb, ?_⟩
  · obtain ⟨a,_,_,_,ha,_⟩ := around hpos hw hp 0
    exact ⟨a,ha⟩
  · intro i hd
    have h' := down_return hpos hw hp (height_lip x) i hd
    exact ⟨h'.1,h'.2.trans hgn⟩
  have hu : 2 * (tau x : ℝ) / n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hb)
  have hd : 0 ≤ 2 * (tau x : ℝ) / n := by positivity
  simp [scaled, Set.projIcc, hu, hd]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
