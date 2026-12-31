/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.GapProbability
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Survival of a signed bridge with forbidden spikes at level zero -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


variable {ι : Type} [Fintype ι]

/-- A positive step or spike may only occur with strictly positive remaining
total, including that step. At zero total this describes the admissible
orders after a distinguished spike making a full turn. -/
def survives (w : ι → ℤ) (s : Finset ι) (x : ι → ℝ) : Prop :=
  ∀ j ∈ s, w j = -1 ∨ 0 < ∑ i ∈ s, if x j ≤ x i then w i else 0

/-- The coordinates to be integrated all lie strictly after the cut t. -/
def survivalEvent (w : ι → ℤ) (s : Finset ι) (t : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i ∈ s, t < x i) ∧ survives w s x}

theorem survival_measurable (w : ι → ℤ) (s : Finset ι) {t : (ι → ℝ) → ℝ}
    (ht : Measurable t) : MeasurableSet {x | x ∈ survivalEvent w s (t x)} := by
  change MeasurableSet {x | (∀ i ∈ s, t x < x i) ∧ survives w s x}
  simp only [survives,Set.ofPred_and,Set.ofPred_forall,
    Set.ofPred_or]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun i : ι => MeasurableSet.iInter fun _ : i ∈ s =>
      measurableSet_lt ht (measurable_pi_apply i)
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.union (MeasurableSet.const _)
  exact measurableSet_lt measurable_const (Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i))
      measurable_const measurable_const)

variable [DecidableEq ι]

omit [Fintype ι] in
theorem survival_erase (w : ι → ℤ) {s : Finset ι} {x : ι → ℝ} {i : ι} (hi : i ∈ s)
    (hm : ∀ j ∈ s.erase i, x i < x j) :
    survives w s x ↔ (w i = -1 ∨ 0 < ∑ j ∈ s, w j) ∧ survives w (s.erase i) x := by
  have he : (∑ j ∈ s, if x i ≤ x j then w j else 0) = ∑ j ∈ s, w j := by
    refine Finset.sum_congr rfl fun j hj => ite_eq_left ?_
    by_cases h : j = i
    · exact h ▸ le_rfl
    exact (hm j (Finset.mem_erase.mpr ⟨h,hj⟩)).le
  have hf (j) (hj : j ∈ s.erase i) :
      (∑ l ∈ s, if x j ≤ x l then w l else 0) =
        ∑ l ∈ s.erase i, if x j ≤ x l then w l else 0 := by
    rw [← Finset.sum_erase_add _ _ hi,ite_eq_right (not_le.mpr (hm j hj)),add_zero]
  constructor
  · intro h
    refine ⟨by rw [← he]; exact h i hi,fun j hj => ?_⟩
    rw [← hf j hj]
    exact h j (Finset.mem_erase.mp hj).2
  rintro ⟨ha,hb⟩ j hj
  by_cases h : j = i
  · subst j; rw [he]; exact ha
  have hj' := Finset.mem_erase.mpr ⟨h,hj⟩
  rw [hf j hj']
  exact hb j hj'

local notation "U" => (volume.restrict (Set.Ico (0:ℝ) 1))

/-- Resample one uniform coordinate, leaving a full independent vector
for the induction on the remaining labels. -/
theorem resample_coord (i : ι) {E : Set (ι → ℝ)} (hm : MeasurableSet E) :
    Measure.pi (fun _ : ι => U) E =
    ∫⁻ t, Measure.pi (fun _ : ι => U) {x | Function.update x i t ∈ E} ∂U := by
  have := circle_prob
  let μ := fun _ : ι => U
  let f := E.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hm
  have hg : Measurable (fun p : (ι → ℝ) × ℝ => f (Function.update p.1 i p.2)) :=
    hf.comp (by fun_prop)
  have he : (∫⁻ x, f x ∂Measure.pi μ) =
      ∫⁻ x, (∫⁻ t, f (Function.update x i t) ∂U) ∂Measure.pi μ := by
    refine lintegral_eq_of_lmarginal_eq (μ := μ) {i} hf (Measurable.lintegral_prod_right (by exact hg)) ?_
    rw [lmarginal_singleton,lmarginal_singleton]
    funext x
    simp [μ]
  unfold f at he
  rw [lintegral_indicator hm,setLIntegral_const,one_mul] at he
  refine he.trans ?_
  rw [lintegral_lintegral_swap (by exact hg.aemeasurable)]
  apply lintegral_congr
  intro t
  have hm' : MeasurableSet {x : ι → ℝ | Function.update x i t ∈ E} :=
    hm.preimage (show Measurable (fun x : ι → ℝ => Function.update x i t) by fun_prop)
  rw [← one_mul (Measure.pi _ _), ← setLIntegral_const,← lintegral_indicator hm']
  rfl

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
