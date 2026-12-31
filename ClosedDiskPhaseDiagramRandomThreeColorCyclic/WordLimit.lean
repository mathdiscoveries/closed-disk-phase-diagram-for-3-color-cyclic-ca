/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.WordTransfer
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.FiniteLimit

/-! # Reduction at diverging intensity to a counting problem for binary words -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing

theorem word_limit (ν : Law)
    (hword : ∀ U : Set TimePoint, IsOpen U → ∀ r : ℝ, 0 ≤ r → r < ν.toMeasure.real U →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, [NeZero m] → M ≤ m →
        r ≤ 2 * ((forcingWords m ε U).card / (2:ℝ)^m))
    {f : ℕ → ℕ} {p : ℕ → ColorProbTriple} (hf : Tendsto f atTop atTop)
    (hp : Tendsto (fun i => intensity (f i) (p i)) atTop atTop) :
    Tendsto (fun i => lawScaledTransient (f i) (p i)) atTop (𝓝 ν) := by
  let g := fun i => max 3 (f i)
  have he : g =ᶠ[atTop] f :=
    (hf.eventually (eventually_ge_atTop 3)).mono fun i hi => max_eq_right hi
  have hg : Tendsto g atTop atTop := hf.congr' he.symm
  have hi : Tendsto (fun i => intensity (g i) (p i)) atTop atTop :=
    hp.congr' (he.mono fun i h => by simp only [h])
  let (i : ℕ) : NeZero (g i) := ⟨by unfold g; omega⟩
  have hh : Tendsto (fun i => lawScaledTransient (g i) (p i)) atTop (𝓝 ν) := by
    apply tendsto_of_forall_isOpen_le_liminf'
    intro U hU
    apply le_of_forall_lt_imp_le_of_dense
    intro a ha
    have ha' := ENNReal.toReal_lt_toReal (ne_top_of_lt ha) (measure_ne_top ν.toMeasure U)
    obtain ⟨ε,hε,hε',M,hM,h⟩ :=
      hword U hU a.toReal ENNReal.toReal_nonneg (ha'.mpr ha)
    have ht := count_uniform hg hi hε
    rw [← ENNReal.liminf_add_of_right_tendsto_zero ht
      (fun i => (lawScaledTransient (g i) (p i)).toMeasure U)]
    refine le_liminf_of_le (h := ?_)
    filter_upwards [hi.eventually (eventually_ge_atTop (M:ℝ))] with i hii
    have hr : a.toReal ≤ 1 := le_trans (ha'.mpr ha).le (by rw [← probReal_univ (μ := ν.toMeasure)]; exact measureReal_mono (Set.subset_univ _))
    have hb := word_transfer (p i) (show 3 ≤ g i from le_max_left _ _) hε' hM hii U
      hU.measurableSet ENNReal.toReal_nonneg hr h
    rwa [ENNReal.ofReal_toReal (ne_top_of_lt ha)] at hb
  exact hh.congr' (he.mono fun i h => by simp only [h])

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
