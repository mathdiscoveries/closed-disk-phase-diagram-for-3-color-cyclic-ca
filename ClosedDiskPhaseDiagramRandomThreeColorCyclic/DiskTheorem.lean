/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.RootWord
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Classification
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.FiniteConverse

/-! # Weak limits on the entire closed disk -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


/-- The forest count supplies the open-set lower bound for the embedded walk. -/
theorem high_forward {f : ℕ → ℕ} {p : ℕ → ColorProbTriple} (hf : Tendsto f atTop atTop)
    (hp : Tendsto (fun i => intensity (f i) (p i)) atTop atTop) :
    Tendsto (fun i => lawScaledTransient (f i) (p i)) atTop (𝓝 lawLInfty) := by
  refine word_limit lawLInfty ?_ hf hp
  intro U hu r hr hr'
  obtain ⟨η,hη,h⟩ := Ladder.screen_lower hu hr hr'
  let ε := min (η/16) (1/4)
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually
    (gt_mem_nhds (show (0:ℝ) < η/2 by positivity))
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((h.and ht).and (eventually_gt_atTop 0))
  refine ⟨ε, by unfold ε; positivity, min_le_right _ _, M, (hM M le_rfl).2, ?_⟩
  intro m inst hm
  have he : 8*ε + 1/m ≤ η := by
    have := (hM m hm).1.2
    have hb : ε ≤ η/16 := min_le_left _ _
    linarith
  exact (hM m hm).1.1.trans (mul_le_mul_of_nonneg_left (Ladder.root_count m U he) (by norm_num))

/-- Joint forward convergence allows arbitrary sequences of sizes tending to infinity. -/
theorem disk_forward (f : ℕ → ℕ) (p : ℕ → ColorProbTriple) (z : Disk) (hf : Tendsto f atTop atTop)
    (h : Tendsto (fun i => diskInvariant (f i) (p i)) atTop (𝓝 z)) :
    Tendsto (fun i => lawScaledTransient (f i) (p i)) atTop (𝓝 (diskLaw z)) := by
  by_cases hz : z = 0
  · subst z
    rw [diskLaw,ite_eq_left rfl]
    apply high_forward hf
    rw [tendsto_subtype_rng] at h
    change Tendsto _ _ (𝓝 (0 : ℂ)) at h
    rw [tendsto_zero_iff_norm_tendsto_zero] at h
    simp only [disk_radius] at h
    have he : Tendsto (fun i => (1 + intensity (f i) (p i))⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall fun i => inv_pos.mpr
        (add_pos_of_pos_of_nonneg zero_lt_one (intensity_nonnegative _ _))⟩
    have hh := tendsto_inv_nhdsGT_zero.comp he
    simp only [Function.comp_def, inv_inv] at hh
    apply tendsto_atTop.2
    intro b
    filter_upwards [hh.eventually (eventually_ge_atTop (1+b))] with i hi
    exact le_of_add_le_add_left hi
  exact nonzero_forward hz hf h

/-- The paper's theorem "Closed-disk classification".
The disk parametrizes all attainable limits homeomorphically.
For every sequence of triples and every proposed weak limit, convergence is
equivalent to convergence of the invariant to its corresponding disk point. -/
theorem three_color_cyclic_ca_closed_disk_classification :
    ∃ L : Disk ≃ₜ LimitSpace,
      (L 0 : Law) = lawLInfty ∧
      (∀ z : Disk, z ≠ 0 → (L z : Law) = lawStepSpike (lambdaOf z) (muOf z)) ∧
      (∀ (p : ℕ → ColorProbTriple) (ν : Law),
        Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 ν) ↔
        ∃ z : Disk, Tendsto (fun n => diskInvariant n (p n)) atTop (𝓝 z) ∧
          ν = (L z : Law)) := by
  obtain ⟨L,hL⟩ := transfer_homeomorphism disk_forward
  refine ⟨L,?_,?_,?_⟩
  · rw [hL,diskLaw,ite_eq_left rfl]
  · intro z hz
    rw [hL,diskLaw,ite_eq_right hz]
  intro p ν
  simp_rw [hL]
  exact transfer_iff disk_forward id p ν tendsto_id

/-- The paper's theorem "Global identifiability and disk homeomorphism".
The specified map is a homeomorphism onto its image,
with unique finite parameters and a distinct center. -/
theorem disk_identifiability :
    (∃ L : Disk ≃ₜ Set.range diskLaw, ∀ z, (L z : Law) = diskLaw z) ∧
    (∀ a b c d : ℝ≥0, lawStepSpike a b = lawStepSpike c d ↔ (a,b) = (c,d)) ∧
    (∀ a b : ℝ≥0, lawStepSpike a b ≠ lawLInfty) := by
  exact ⟨transfer_range disk_forward, finite_parameters, finite_ne_center⟩

/-- The paper's proposition "Center limit for arbitrary spike rates".
Arbitrary spike parameters are allowed at diverging winding scale. -/
theorem center_limit (a b : ℕ → ℝ≥0) (ha : Tendsto a atTop atTop) :
    Tendsto (fun k => lawStepSpike (a k) (b k)) atTop (𝓝 lawLInfty) := by
  exact transfer_center disk_forward a b ha

/-- The paper's theorem "Complete explicit realization".
The displayed weights are probability triples at each size
and realize both the disk point and its law. -/
theorem complete_realization (z : Disk) :
    ∃ p : ℕ → ColorProbTriple, (∀ n, (p n).val = realizingWeights z n) ∧
      Tendsto (fun n => diskInvariant n (p n)) atTop (𝓝 z) ∧
      Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 (diskLaw z)) := by
  exact transfer_realize disk_forward z

/-- The paper's theorem "Subsequential convergence criterion".
The same equivalence holds along every subsequence, so
each subsequential weak limit belongs to the displayed family. -/
theorem subsequence_classification (p : ℕ → ColorProbTriple) (ν : Law)
    (f : ℕ → ℕ) (hf : StrictMono f) :
    Tendsto (fun k => lawScaledTransient (f k) (p (f k))) atTop (𝓝 ν) ↔
      ∃ z : Disk, Tendsto (fun k => diskInvariant (f k) (p (f k))) atTop (𝓝 z) ∧
        ν = diskLaw z := by
  exact transfer_iff disk_forward f (p ∘ f) ν hf.tendsto_atTop

/-- The paper's corollary "Infinite-winding characterization".
Characterization of convergence to the center. -/
theorem infinite_winding_iff (p : ℕ → ColorProbTriple) :
    Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 lawLInfty) ↔
      Tendsto (fun n => intensity n (p n)) atTop atTop := by
  exact transfer_infinite disk_forward p

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
