/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.RunHeight
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.RunSigns

/-! # Sampling the lift at every change of level -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n] {x : Fin n → Fin 3} {H : ℤ → ℤ}

theorem active_zero {i : Fin n} (hi : i ∈ activeSites (runCode Finset.univ x)) : x i = 0 := by
  by_contra h
  simp [activeSites,runCode,runLength,h] at hi

theorem run_bridge (hs : ∀ i : ℤ, H (i+1) - H i = edge x (i:Fin n))
    {a b : ℤ} (ha : x a = 0) (hb : x b = 0) (hab : a < b)
    (hc : ∀ j : ℤ, a < j → j < b → (j:Fin n) ∉ activeSites (runCode Finset.univ x)) :
    H b - H a = 3 * runCode Finset.univ x b := by
  by_cases h : ∃ j : ℤ, a < j ∧ j < b ∧ x j = 0
  · obtain ⟨j,hj,hj',hx⟩ := h
    have hl := run_bridge hs ha hx hj (fun k hk hk' => hc k hk (hk'.trans hj'))
    have hr := run_bridge hs hx hb hj' (fun k hk hk' => hc k (hj.trans hk) hk')
    have hz := hc j hj hj'
    simp [activeSites] at hz
    rw [hz] at hl
    omega
  exact run_height hs ha hb hab (fun j hj hj' hz => h ⟨j,hj,hj',hz⟩)
termination_by (b-a).toNat
decreasing_by all_goals omega

theorem bridge_samples (hs : ∀ i : ℤ, H (i+1) - H i = edge x (i:Fin n))
    {t : ℤ → ℤ} (ht : StrictMono t)
    (hr : ∀ u : ℤ, (u:Fin n) ∈ activeSites (runCode Finset.univ x) ↔ ∃ i, t i = u) :
    (∀ i, H (t (i+1)) - H (t i) = 3 * runCode Finset.univ x (t (i+1))) ∧
    (∀ i u, t i ≤ u → u < t (i+1) → x u = x (t i) → H u = H (t i)) := by
  have ha (i) := active_zero ((hr (t i)).mpr ⟨i,rfl⟩)
  have hb (i j) (hl : t i < j) (hu : j < t (i+1)) :
      (j:Fin n) ∉ activeSites (runCode Finset.univ x) := by
    intro hj
    obtain ⟨k,rfl⟩ := (hr j).mp hj
    have := ht.lt_iff_lt.mp hl
    have := ht.lt_iff_lt.mp hu
    omega
  refine ⟨fun i => run_bridge hs (ha i) (ha (i+1)) (ht (by omega)) (hb i),?_⟩
  intro i u hl hu hx
  rcases hl.eq_or_lt with rfl|hl'
  · rfl
  have he := run_bridge hs (ha i) (hx.trans (ha i)) hl' (fun k hk hk' => hb i k hk (hk'.trans hu))
  have hz := hb i u hl' hu
  simp [activeSites] at hz
  rw [hz] at he
  omega

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
