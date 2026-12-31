/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Lift
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Records

/-! # Evolution by expanding window maxima on the lift -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing

/-- Height after t updates on the integer line. -/
def wave (h : ℤ → ℤ) (t : ℕ) (i : ℤ) :=
  (Finset.Icc (i-t) (i+t)).sup' ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ h

variable {h : ℤ → ℤ}

theorem wave_attained (h : ℤ → ℤ) (t : ℕ) (i : ℤ) :
    ∃ j, i-t ≤ j ∧ j ≤ i+t ∧ wave h t i = h j := by
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup' (s := Finset.Icc (i-t) (i+t))
    ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ h
  exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, he⟩

theorem le_wave (h : ℤ → ℤ) (t : ℕ) (i j : ℤ) (hl : i-t ≤ j) (hr : j ≤ i+t) :
    h j ≤ wave h t i :=
  Finset.le_sup' h (Finset.mem_Icc.mpr ⟨hl,hr⟩)

theorem wave_step (h : ℤ → ℤ) (t : ℕ) (i : ℤ) :
    wave h (t+1) i = max (wave h t i) (max (wave h t (i-1)) (wave h t (i+1))) := by
  apply le_antisymm
  · obtain ⟨j,hl,hr,he⟩ := wave_attained h (t+1) i
    rw [he]
    by_cases hj : j < i-t
    · exact le_max_of_le_right (le_max_of_le_left (le_wave h t (i-1) j (by omega) (by omega)))
    by_cases hk : i+t < j
    · exact le_max_of_le_right (le_max_of_le_right (le_wave h t (i+1) j (by omega) (by omega)))
    exact le_max_of_le_left (le_wave h t i j (by omega) (by omega))
  have bound (k : ℤ) (hl : i-1 ≤ k) (hr : k ≤ i+1) : wave h t k ≤ wave h (t+1) i := by
    obtain ⟨j,ha,hb,he⟩ := wave_attained h t k
    rw [he]
    exact le_wave _ _ _ _ (by omega) (by omega)
  exact max_le (bound i (by omega) (by omega)) (max_le (bound _ le_rfl (by omega))
    (bound _ (by omega) le_rfl))

theorem wave_lip (hs : ∀ i, h i - 1 ≤ h (i+1) ∧ h (i+1) ≤ h i + 1) (t : ℕ) (i : ℤ) :
    wave h t i - 1 ≤ wave h t (i+1) ∧ wave h t (i+1) ≤ wave h t i + 1 := by
  constructor
  · obtain ⟨j,hl,hr,he⟩ := wave_attained h t i
    have := le_wave h t (i+1) (j+1) (by omega) (by omega)
    have := (hs j).1
    omega
  obtain ⟨j,hl,hr,he⟩ := wave_attained h t (i+1)
  have := le_wave h t i (j-1) (by omega) (by omega)
  have h' := (hs (j-1)).2
  rw [sub_add_cancel] at h'
  omega

theorem near_successor {a b : ℤ} (ha : a-1 ≤ b) (hb : b ≤ a+1) :
    (b : Fin 3) = (a : Fin 3) + 1 ↔ b = a+1 := by
  rw [← sub_eq_iff_eq_add', ← Int.cast_sub]
  have h' : b-a = -1 ∨ b-a = 0 ∨ b-a = 1 := by omega
  rw [show b = a+1 ↔ b-a = 1 by omega]
  rcases h' with he|he|he <;> rw [he] <;> decide

variable {n : ℕ} [NeZero n]

theorem height_lip (x : Fin n → Fin 3) (i : ℤ) :
    height x i - 1 ≤ height x (i+1) ∧ height x (i+1) ≤ height x i + 1 := by
  rw [sub_eq_iff_eq_add.mp (height_step x i)]
  unfold edge
  split_ifs <;> omega

/-- One maximization performs exactly the color update, including flat edges. -/
theorem wave_color (x : Fin n → Fin 3) (t : ℕ) (i : ℤ) :
    (wave (height x) t i : Fin 3) = step^[t] (oriented x) (i : Fin n) := by
  induction t generalizing i with
  | zero =>
    obtain ⟨j,ha,hb,he⟩ := wave_attained (height x) 0 i
    rw [he, show j = i by omega, height_cast]
    rfl
  | succ t ih =>
    rw [wave_step, Function.iterate_succ_apply', step, ← Int.cast_one (R := Fin n),
      ← Int.cast_sub, ← Int.cast_add, ← ih, ← ih, ← ih]
    have hl := wave_lip (height_lip x) t (i-1)
    rw [sub_add_cancel] at hl
    have hr := wave_lip (height_lip x) t i
    simp only [near_successor (a := wave (height x) t i) (b := wave (height x) t (i-1)) (by omega) (by omega), near_successor hr.1 hr.2]
    split_ifs with hc
    · rw [show max (wave (height x) t i)
        (max (wave (height x) t (i-1)) (wave (height x) t (i+1))) =
          wave (height x) t i + 1 by omega, Int.cast_add, Int.cast_one]
    rw [max_eq_left (by omega)]

/-- Congruence of two profiles determines all their slopes. -/
theorem equal_slope {a b c d : ℤ} (h₁ : a-1 ≤ b ∧ b ≤ a+1) (h₂ : c-1 ≤ d ∧ d ≤ c+1)
    (ha : (a : Fin 3) = c) (hb : (b : Fin 3) = d) : b-a = d-c := by
  have he : ((b-a : ℤ) : Fin 3) = ((d-c : ℤ) : Fin 3) := by simp [ha,hb]
  have hinj : ∀ i j : ℤ, -1 ≤ i → i ≤ 1 → -1 ≤ j → j ≤ 1 →
      (i : Fin 3) = j → i = j := by
    intro i j hi hi' hj hj'
    have hI : i = -1 ∨ i = 0 ∨ i = 1 := by omega
    have hJ : j = -1 ∨ j = 0 ∨ j = 1 := by omega
    rcases hI with rfl|rfl|rfl <;> rcases hJ with rfl|rfl|rfl <;> decide
  exact hinj _ _ (by omega) (by omega) (by omega) (by omega) he

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
