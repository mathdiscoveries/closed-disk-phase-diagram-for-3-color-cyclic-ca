/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Definitions
public import Mathlib.Data.Nat.Choose.Sum

/-! # Inclusion and exclusion for events with exchangeable intersections -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem avoid_events {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (E : ι → Set Ω) (hm : ∀ i, MeasurableSet (E i)) (g : ℕ → ℝ)
    (h : ∀ A : Finset ι, μ.real {w | ∀ i ∈ A, w ∈ E i} = g A.card) :
    μ.real {w | ¬∃ i, w ∈ E i} =
      ∑ j ∈ Finset.range (Fintype.card ι + 1), (Nat.choose (Fintype.card ι) j : ℝ) *
        ((-1:ℝ)^j * g j) := by
  let S := {w | ¬∃ i, w ∈ E i}
  let T := fun A : Finset ι => {w | ∀ i ∈ A, w ∈ E i}
  have hS : MeasurableSet S := by
    have he : S = (⋃ i, E i)ᶜ := by ext; simp [S]
    rw [he]
    exact (MeasurableSet.iUnion hm).compl
  have hT (A) : MeasurableSet (T A) := by
    have he : T A = ⋂ i ∈ A, E i := by ext; simp [T]
    rw [he]
    exact MeasurableSet.biInter A.countable_toSet (fun i _ => hm i)
  have he : S.indicator (fun _ => (1:ℝ)) =
      fun w => ∑ A ∈ (Finset.univ : Finset ι).powerset,
        (T A).indicator (fun _ => (-1:ℝ)^A.card) w := by
    funext w
    let f := fun i => (E i).indicator (fun _ => (-1:ℝ)) w
    trans ∏ i, (1 + f i)
    · by_cases hs : w ∈ S
      · have hn : ∀ i, w ∉ E i := not_exists.mp hs
        simp [Set.indicator_of_mem hs,f,hn]
      have hh : ∃ i, w ∈ E i := not_not.mp hs
      obtain ⟨i,hi⟩ := hh
      rw [Set.indicator_of_notMem hs, Finset.prod_eq_zero (Finset.mem_univ i)
        (show 1 + f i = 0 by simp [f,hi])]
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases ha : w ∈ T A
    · rw [Set.indicator_of_mem ha, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => Set.indicator_of_mem (ha i hi) _
    rw [Set.indicator_of_notMem ha]
    change ¬∀ i ∈ A, w ∈ E i at ha
    push Not at ha
    obtain ⟨i,hi,hne⟩ := ha
    exact Finset.prod_eq_zero hi (Set.indicator_of_notMem hne _)
  have hi := congrArg (fun f : Ω → ℝ => ∫ w, f w ∂μ) he
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, integral_finsetSum] at hi
  · rw [hi]
    have hh :=
      (Finset.sum_powerset_apply_card (x := (Finset.univ : Finset ι))
        (fun j => (-1:ℝ)^j * g j))
    simp only [Finset.card_univ,nsmul_eq_mul] at hh
    refine Eq.trans ?_ hh
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [integral_indicator (hT A), setIntegral_const, smul_eq_mul,mul_comm,← h]
  exact fun A _ => (integrable_const _).indicator (hT A)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
