/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.LowLimit
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Classification

/-! # Identification at vanishing intensity -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem polar_subseq {f : ℕ → ℕ} {p : ℕ → ColorProbTriple} {z : Disk} (hz : z ≠ 0)
    (h : Tendsto (fun i => diskInvariant (f i) (p i)) atTop (𝓝 z)) :
    Tendsto (fun i => intensity (f i) (p i)) atTop (𝓝 (lambdaOf z : ℝ)) ∧
    Tendsto (fun i => phase (f i) (p i)) atTop (𝓝 (turn (muOf z))) := by
  have he (i) := read_polar (z := diskInvariant (f i) (p i)) (intensity_nonnegative _ _)
    (show ‖phase (f i) (p i)‖ = 1 from Complex.norm_exp_ofReal_mul_I _) rfl
  exact ⟨(NNReal.tendsto_coe.mpr ((lambda_continuous hz).tendsto.comp h)).congr
    (fun i => (he i).2.1), ((turn_continuous hz).tendsto.comp h).congr (fun i => (he i).2.2)⟩

theorem boundary_realize (z : Disk) (hz : z ≠ 0) (ha : lambdaOf z = 0) :
    ∃ p : ℕ → ColorProbTriple, (∀ n, (p n).val = realizingWeights z n) ∧
      Tendsto (fun n => diskInvariant n (p n)) atTop (𝓝 z) ∧
      Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 (diskLaw z)) := by
  obtain ⟨p,hp,h⟩ := realize_coordinate z
  obtain ⟨hi,ht⟩ := (polar_iff z hz p).mp h
  rw [ha] at hi
  simp only [diskLaw,ite_eq_right hz,ha]
  exact ⟨p,hp,h,low_limit _ (f := id) tendsto_id hi ht⟩

theorem boundary_iff (p : ℕ → ColorProbTriple) (b : ℝ≥0)
    (hi : Tendsto (fun n => intensity n (p n)) atTop (𝓝 0)) :
    Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 (lawStepSpike 0 b)) ↔
      Tendsto (fun n => phase n (p n)) atTop (𝓝 (turn b)) := by
  refine ⟨?_,fun h => low_limit b (f := id) tendsto_id hi h⟩
  intro hl
  apply tendsto_of_subseq_tendsto
  intro g hg
  obtain ⟨z,k,hk,hz⟩ := CompactSpace.tendsto_subseq (fun i => diskInvariant (g i) (p (g i)))
  let u := g ∘ k
  have hu : Tendsto u atTop atTop := hg.comp hk.tendsto_atTop
  have hne : z ≠ 0 := by
    have hh : Tendsto (fun i => ‖(diskInvariant (u i) (p (u i))).val‖) atTop (𝓝 (1:ℝ)) := by
      simp only [disk_radius]
      simpa only [Function.comp_apply,add_zero,inv_one] using
        (tendsto_const_nhds.add (hi.comp hu)).inv₀ (by norm_num : (1:ℝ) + 0 ≠ 0)
    have he : ‖z.val‖ = 1 := tendsto_nhds_unique (tendsto_subtype_rng.mp hz).norm hh
    intro h
    rw [h] at he
    change ‖(0:ℂ)‖ = 1 at he
    simp at he
  have hp := (polar_subseq (f := u) (p := p ∘ u) hne hz).2
  have he := tendsto_nhds_unique (hl.comp hu)
    (low_limit _ (p := p ∘ u) hu (hi.comp hu) hp)
  have hb : b = muOf z := congrArg Prod.snd ((finite_parameters _ _ _ _).mp he)
  rw [hb]
  exact ⟨k,hp⟩

theorem minimum_zero (p : ℕ → ColorProbTriple)
    (hi : Tendsto (fun n => intensity n (p n)) atTop (𝓝 0))
    (hm : Tendsto (fun n => minCount n (p n)) atTop atTop) :
    Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 (lawStepSpike 0 0)) := by
  apply (boundary_iff p 0 hi).mpr
  rw [NNReal.coe_zero,turn_zero]
  exact minimum_phase hi hm

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
