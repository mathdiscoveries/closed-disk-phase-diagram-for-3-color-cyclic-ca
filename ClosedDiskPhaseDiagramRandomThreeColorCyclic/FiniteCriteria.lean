/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.FiniteLimit
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Classification

/-! # Necessary divergence for the stick law and a sufficient finite-rate criterion -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem center_necessary (p : ℕ → ColorProbTriple)
    (h : Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 lawLInfty)) :
    Tendsto (fun n => intensity n (p n)) atTop atTop := by
  apply (disk_zero_iff p).mp
  apply tendsto_of_subseq_tendsto
  intro g hg
  obtain ⟨z,k,hk,hz⟩ := CompactSpace.tendsto_subseq (fun i => diskInvariant (g i) (p (g i)))
  by_cases he : z = 0
  · subst z
    exact ⟨k,hz⟩
  have ht := hg.comp hk.tendsto_atTop
  have hx : diskLaw z = lawLInfty := tendsto_nhds_unique
    (nonzero_forward he (p := p ∘ g ∘ k) ht hz) (h.comp ht)
  rw [diskLaw,ite_eq_right he] at hx
  exact (finite_ne_center _ _ hx).elim

theorem minimum_sufficient (p : ℕ → ColorProbTriple) (a : ℝ≥0)
    (hi : Tendsto (fun n => intensity n (p n)) atTop (𝓝 (a:ℝ)))
    (hm : Tendsto (fun n => minCount n (p n)) atTop atTop) :
    Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 (lawStepSpike a 0)) := by
  apply finite_forward a 0 (f := id) tendsto_id hi
  rw [NNReal.coe_zero,turn_zero]
  exact minimum_phase hi hm

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
