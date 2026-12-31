/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.DensityDomination

/-! # Size bias in the three Poisson coordinates -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem poisson_shift (a : ℝ≥0) (n : ℕ) :
    (↑(n+1:ℕ):ℝ) * (poissonMeasure a).real {n+1} = (a:ℝ)*(poissonMeasure a).real {n} := by
  rw [poissonMeasure_real_singleton,poissonMeasure_real_singleton,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

theorem shift_first (a b : ℝ≥0) :
    HasSum (fun k : Counts => (k.1:ℝ) * (conditionalLaw (k.1-1,k.2.1,k.2.2)).toMeasure.real {1} *
      countMass a b k) ((a:ℝ)*(lawStepSpike a b).toMeasure.real {1}) := by
  let f := fun k : Counts => (k.1+1,k.2.1,k.2.2)
  have hf : Function.Injective f := by
    rintro ⟨i,j,q⟩ ⟨i',j',q'⟩ h
    simpa [f] using h
  apply (hf.hasSum_iff ?_).mp
  · convert! (count_series a b (measurableSet_singleton 1)).mul_left (a:ℝ) using 1
    ext k
    simp only [Function.comp_apply,f,Nat.add_sub_cancel,countMass]
    have h := poisson_shift a k.1
    linear_combination (norm := ring) (conditionalLaw k).toMeasure.real {1} *
      (poissonMeasure a).real {k.2.1} * (poissonMeasure b).real {k.2.2} * h
  rintro ⟨i,j,q⟩ hn
  cases i with
  | zero => simp
  | succ t => exact (hn ⟨(t,j,q),rfl⟩).elim

theorem shift_second (a b : ℝ≥0) :
    HasSum (fun k : Counts => (k.2.1:ℝ) * (conditionalLaw (k.1,k.2.1-1,k.2.2)).toMeasure.real {1} *
      countMass a b k) ((a:ℝ)*(lawStepSpike a b).toMeasure.real {1}) := by
  let f := fun k : Counts => (k.1,k.2.1+1,k.2.2)
  have hf : Function.Injective f := by
    rintro ⟨i,j,q⟩ ⟨i',j',q'⟩ h
    simpa [f] using h
  apply (hf.hasSum_iff ?_).mp
  · convert! (count_series a b (measurableSet_singleton 1)).mul_left (a:ℝ) using 1
    ext k
    simp only [Function.comp_apply,f,Nat.add_sub_cancel,countMass]
    have h := poisson_shift a k.2.1
    linear_combination (norm := ring) (conditionalLaw k).toMeasure.real {1} *
      (poissonMeasure a).real {k.1} * (poissonMeasure b).real {k.2.2} * h
  rintro ⟨i,j,q⟩ hn
  cases j with
  | zero => simp
  | succ t => exact (hn ⟨(i,t,q),rfl⟩).elim

theorem shift_third (a b : ℝ≥0) :
    HasSum (fun k : Counts => (k.2.2:ℝ) * (conditionalLaw (k.1,k.2.1,k.2.2-1)).toMeasure.real {1} *
      countMass a b k) ((b:ℝ)*(lawStepSpike a b).toMeasure.real {1}) := by
  let f := fun k : Counts => (k.1,k.2.1,k.2.2+1)
  have hf : Function.Injective f := by
    rintro ⟨i,j,q⟩ ⟨i',j',q'⟩ h
    simpa [f] using h
  apply (hf.hasSum_iff ?_).mp
  · convert! (count_series a b (measurableSet_singleton 1)).mul_left (b:ℝ) using 1
    ext k
    simp only [Function.comp_apply,f,Nat.add_sub_cancel,countMass]
    have h := poisson_shift b k.2.2
    linear_combination (norm := ring) (conditionalLaw k).toMeasure.real {1} *
      (poissonMeasure a).real {k.1} * (poissonMeasure a).real {k.2.1} * h
  rintro ⟨i,j,q⟩ hn
  cases q with
  | zero => simp
  | succ t => exact (hn ⟨(i,j,t),rfl⟩).elim


end ClosedDiskPhaseDiagramRandomThreeColorCyclic
