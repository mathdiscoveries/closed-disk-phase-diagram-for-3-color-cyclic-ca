/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SignedDiagonal
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Removal
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Identification
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Punctured

/-! # Left-hand density and uniqueness of the finite parameters -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem near_series (a b : ℝ≥0) :
    HasSum (fun k => nearCoefficient k * countMass a b k)
      ((a:ℝ)*Real.exp (-2*a)*besselOne (2*a) +
        (2*a+b)*(lawStepSpike a b).toMeasure.real {1}) := by
  convert! (((signed_diagonal a b).add (shift_first a b)).add
    (shift_second a b)).add (shift_third a b) using 1
  · ext k
    simp only [nearCoefficient,add_mul]
  ring

/-- The paper's theorem "Left-limit density at 1⁻".
Left-hand density at one, excluding the atom. -/
theorem left_density (a b : ℝ≥0) :
    let P := (lawStepSpike a b).toMeasure
    let l : ℝ := a
    let m : ℝ := b
    Tendsto (fun ε : ℝ => P.real {t | 1-ε < t.val ∧ t.val < 1} / ε) (𝓝[>] 0)
      (𝓝 (l * Real.exp (-2*l) * besselOne (2*l) + (2*l+m) * P.real {1})) := by


  dsimp only
  rw [← (near_series a b).tsum_eq]
  exact average_density a b nearCoefficient fixed_coefficient

theorem finite_parameters (a b c d : ℝ≥0) :
    lawStepSpike a b = lawStepSpike c d ↔ (a,b) = (c,d) := by
  constructor
  · intro h
    have ht := left_density a b
    rw [h] at ht
    have he := tendsto_nhds_unique ht (left_density c d)
    have hac : a = c := by
      rcases lt_trichotomy a c with h'|h'|h'
      · have hn := density_order h h'
        rw [h] at hn
        exact (hn.ne he).elim
      · exact h'
      have hn := density_order h.symm h'
      rw [h] at hn
      exact (hn.ne he.symm).elim
    subst c
    rw [spike_unique h]
  simp only [Prod.mk.injEq]
  rintro ⟨rfl,rfl⟩
  rfl

theorem disk_injective : Function.Injective diskLaw := by
  intro z w h
  by_cases hz : z = 0
  · subst z
    by_contra h'
    exact finite_ne_center (lambdaOf w) (muOf w)
      (by simpa [diskLaw,Ne.symm h'] using h.symm)
  by_cases hw : w = 0
  · subst w
    exact (finite_ne_center (lambdaOf z) (muOf z) (by simpa [diskLaw,hz] using h)).elim
  simp only [diskLaw,ite_eq_right hz,ite_eq_right hw,finite_parameters,Prod.mk.injEq] at h
  apply Subtype.ext
  rw [← polar_inverse z hz,← polar_inverse w hw,h.1,h.2]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
