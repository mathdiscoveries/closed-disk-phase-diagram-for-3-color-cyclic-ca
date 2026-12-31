/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PoissonCoverage
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.FixedCoverage

/-! # The distribution on the zero winding boundary -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

/-- The paper's theorem "Zero-winding boundary law".
Poisson circle-spacing distribution and its upper tail. -/
theorem boundary_distribution (b : ℝ≥0) :
    let P := (lawStepSpike 0 b).toMeasure
    let m : ℝ := b
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, P.real {t | t.val ≤ x} =
      1 + ∑ j ∈ Finset.Ico 1 ⌈1/x⌉₊, (-1 : ℝ)^j * m^j * (1-j*x)^(j-1) /
        j.factorial * Real.exp (-m*j*x)) ∧
    (∀ x ∈ Set.Ico (1/2 : ℝ) 1, P.real {t | x < t.val} = m * Real.exp (-m*x)) := by
  dsimp only
  have hc (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
      (lawStepSpike 0 b).toMeasure.real {t | t.val ≤ x} =
        1 + ∑ j ∈ Finset.Ico 1 ⌈1/x⌉₊, (-1:ℝ)^j * (b:ℝ)^j * (1-j*x)^(j-1) /
          j.factorial * Real.exp (-(b:ℝ)*j*x) := by
    rw [spike_mixture b (measurableSet_le measurable_subtype_coe measurable_const)]
    simp_rw [conditional_coverage _ hx, Finset.mul_sum]
    have hs := hasSum_sum (s := Finset.range ⌈1/x⌉₊)
      (fun j _ => coverage_coefficient b x j)
    rw [hs.tsum_eq,Finset.sum_range_eq_add_Ico _ (Nat.ceil_pos.mpr (one_div_pos.mpr hx.1))]
    simp
  refine ⟨hc,?_⟩
  intro x hx
  have hx' : x ∈ Set.Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) hx.1,hx.2⟩
  have hn : ⌈1/x⌉₊ = 2 := by
    apply le_antisymm (Nat.ceil_le.mpr ((div_le_iff₀ hx'.1).mpr (by norm_num; linarith [hx.1])))
    exact Nat.lt_ceil.mpr ((lt_div_iff₀ hx'.1).mpr (by simpa using hx.2))
  have he := hc x hx'
  rw [hn,show Finset.Ico 1 2 = {1} from by decide, Finset.sum_singleton] at he
  have hs : {t : TimePoint | x < t.val} = {t : TimePoint | t.val ≤ x}ᶜ := by ext; simp
  rw [hs,probReal_compl_eq_one_sub (measurableSet_le measurable_subtype_coe measurable_const),he]
  norm_num

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
