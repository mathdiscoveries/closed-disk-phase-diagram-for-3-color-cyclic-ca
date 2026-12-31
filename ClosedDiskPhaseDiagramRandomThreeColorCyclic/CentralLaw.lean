/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Arcsine
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.UpperFragment

/-! # Distribution of the largest fragment of the independent beta stick -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

/-- The paper's theorem "Central stick-breaking law, after Handa and Pitman–Yor".
The central law is atomless, gives full mass to the
open interval and has the specified upper tail through the endpoint one. -/
theorem infinite_distribution :
    let P := lawLInfty.toMeasure
    P {t | 0 < t.val ∧ t.val < 1} = 1 ∧
    (∀ x : ℝ, P {t | t.val = x} = 0) ∧
    Continuous (fun x : ℝ => P.real {t | t.val ≤ x}) ∧
    (∀ x ∈ Set.Icc (1/2 : ℝ) 1,
      P.real {t | x < t.val} = 2 / Real.pi * Real.sqrt ((1-x)/x)) := by
  refine ⟨center_open, center_no_atoms, center_continuous, ?_⟩
  intro x hx
  rw [measureReal_def, fragment_tail_integral hx.1]
  simpa only [Nat.cast_zero, zero_add] using
    arcsine_tail (show 0 < x by linarith [hx.1]) hx.2

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
