/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BaseCross

/-! # A nearby one and a stop control the next return to record height -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n] {x : Fin n → Fin 3} {L D : ℕ}

theorem gap_strict {a : ℤ} {b : ℤ} (hr : a ∈ records (height x))
    (hn : ∀ j ∈ Set.Ioo a b, j ∉ records (height x))
    (j : ℤ) (hl : a < j) (hu : j < b) : height x j < height x a := by
  obtain ⟨i,_,hi,_,hi',_,_,hm,_⟩ :=
    around (NeZero.pos n) (abs_nonneg _) (height_period x) j
  have he : i ≤ a := le_of_not_gt fun h => hn i ⟨h,by omega⟩ hi'
  by_contra! h
  exact hn j ⟨hl,hu⟩ (fun k hk => (hm k hk).trans ((hr i he).trans h))

theorem one_high (hd : ∀ a : ℤ, ∃ j : ℤ, a < j ∧ j ≤ a+L ∧ oriented x j = 1)
    (hsep : ∀ i j : ℤ, marked (oriented x) i → i < j → j ≤ i+L →
      ¬ marked (oriented x) j)
    (hs : ∀ i : ℤ, jump (oriented x) i = -1 →
      ∃ j : ℤ, i < j ∧ j ≤ i+D ∧ baseHeight x j = baseHeight x (i+1) ∧
        jump (oriented x) j = 1)
    (a u : ℤ) (hau : a ≤ u) (h : height x a ≤ baseHeight x u + 1) :
    ∃ j : ℤ, a < j ∧ j ≤ u + 2*L + D ∧ height x a ≤ height x j := by
  have he (j : ℤ) (hj : oriented x j = 1) : height x j = baseHeight x j + 1 := by
    have := (offset_bounds (oriented x) j).2.2.1 hj
    unfold baseHeight
    omega
  obtain ⟨b,hb,hb',hc⟩ := hd u
  by_cases hneg : ∀ i : ℤ, u ≤ i → i < b → jump (oriented x) i ≠ -1
  · have := base_mono hb.le hneg
    exact ⟨b,by omega,by omega,by rw [he _ hc]; omega⟩
  push Not at hneg
  obtain ⟨i,⟨hi,hi',hij⟩,hmin⟩ := Int.exists_least_of_bdd
    (P := fun i : ℤ => u ≤ i ∧ i < b ∧ jump (oriented x) i = -1)
    ⟨u,fun _ h => h.1⟩ hneg
  have hu := base_mono (x := x) hi (fun k hk hk' he => by
    have := hmin k ⟨hk,by omega,he⟩; omega)
  obtain ⟨j,hj,hj',hjf,hjs⟩ := hs i hij
  obtain ⟨v,hv,hv',hvc⟩ := hd j
  have hm := (offset_bounds (oriented x) j).2.2.2.2.1 (by omega)
  have hh := base_mono (x := x) (a := j+1) (b := v) (by omega) (fun k hk hk' he =>
    hsep j k hm (by omega) (by omega) ((offset_bounds (oriented x) k).2.2.2.2.1 (by omega)))
  refine ⟨v,by omega,by omega,?_⟩
  rw [he _ hvc]
  have := base_step x i
  have := base_step x j
  omega

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
