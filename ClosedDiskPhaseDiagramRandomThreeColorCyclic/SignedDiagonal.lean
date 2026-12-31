/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ShiftMass
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Bessel

/-! # The Bessel term from balanced signed pairs -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem diagonal_shift (a : ℝ≥0) :
    HasSum (fun i : ℕ => (↑(i+1:ℕ):ℝ) * (poissonMeasure a).real {i+1} *
      (poissonMeasure a).real {i+1}) ((a:ℝ)*Real.exp (-2*a)*besselOne (2*a)) := by
  convert! (bessel_extension.1 (2*a)).mul_left ((a:ℝ)*Real.exp (-2*a)) using 1
  ext i
  rw [poisson_shift,poissonMeasure_real_singleton,poissonMeasure_real_singleton,
    show -2*(a:ℝ) = -a + -(a:ℝ) by ring,Real.exp_add,
    show 2*(a:ℝ)/2 = a by ring,show 2*i+1 = i+(i+1) by omega,pow_add (a:ℝ) i]
  ring

theorem signed_diagonal (a b : ℝ≥0) :
    HasSum (fun k : Counts => (if k.1 = k.2.1 then (k.1:ℝ) else 0)*countMass a b k)
      ((a:ℝ)*Real.exp (-2*a)*besselOne (2*a)) := by
  let f := fun u : ℕ × ℕ => (u.1+1,u.1+1,u.2)
  have hf : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simpa [f] using h
  apply (hf.hasSum_iff ?_).mp
  · have h := diagonal_shift a
    have hp : HasSum (fun q : ℕ => (poissonMeasure b).real {q}) 1 := by
      simp_rw [poissonMeasure_real_singleton]
      exact hasSum_one_poissonMeasure b
    have hs := summable_mul_of_summable_norm h.summable.norm hp.summable.norm
    have ht := tsum_mul_tsum_of_summable_norm h.summable.norm hp.summable.norm
    rw [h.tsum_eq,hp.tsum_eq,mul_one] at ht
    rw [ht]
    convert! hs.hasSum using 1
    ext u
    simp only [Function.comp_apply,f,ite_true,countMass]
    ring
  rintro ⟨i,j,q⟩ hn
  by_cases h : i = j
  · subst j
    cases i with
    | zero => simp
    | succ i => exact (hn ⟨(i,q),rfl⟩).elim
  simp [h]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
