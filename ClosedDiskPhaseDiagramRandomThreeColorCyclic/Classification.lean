/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Transfer
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Radius
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Minimum

/-! # Topological consequences of convergence along arbitrary ring sizes -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

variable {F : ℕ → ColorProbTriple → Law}
  (forward : ∀ (f : ℕ → ℕ) (p : ℕ → ColorProbTriple) (z : Disk), Tendsto f atTop atTop →
    Tendsto (fun i => diskInvariant (f i) (p i)) atTop (𝓝 z) →
    Tendsto (fun i => F (f i) (p i)) atTop (𝓝 (diskLaw z)))
include forward

theorem transfer_realize (z : Disk) :
    ∃ p : ℕ → ColorProbTriple, (∀ n, (p n).val = realizingWeights z n) ∧
      Tendsto (fun n => diskInvariant n (p n)) atTop (𝓝 z) ∧
      Tendsto (fun n => F n (p n)) atTop (𝓝 (diskLaw z)) := by
  obtain ⟨p,hp,h⟩ := realize_coordinate z
  exact ⟨p,hp,h,forward id p z tendsto_id h⟩

theorem transfer_center (a b : ℕ → ℝ≥0) (ha : Tendsto a atTop atTop) :
    Tendsto (fun k => lawStepSpike (a k) (b k)) atTop (𝓝 lawLInfty) := by
  choose z hz hl ht hr using fun i => disk_point (a i) (b i)
  have h : Tendsto z atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    change Tendsto _ _ (𝓝 (0:ℂ))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [hr]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun i =>
      le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)) (NNReal.tendsto_coe_atTop.mpr ha))
  have h₀ : diskLaw 0 = lawLInfty := by simp [diskLaw]
  rw [← h₀]
  apply (((transfer_continuous forward).tendsto 0).comp h).congr
  intro i
  simp only [Function.comp_apply,diskLaw,ite_eq_right (hz i),hl,ht]

theorem transfer_range :
    ∃ L : Disk ≃ₜ Set.range diskLaw, ∀ z, (L z : Law) = diskLaw z := by
  let e := Equiv.ofInjective diskLaw disk_injective
  have hc : Continuous e := (transfer_continuous forward).subtype_mk _
  exact ⟨hc.homeoOfEquivCompactToT2,fun _ => rfl⟩

/-- The codomain here uses full sequences. Surjectivity follows by
extracting a disk point from any sequence realizing a weak limit. -/
theorem transfer_homeomorphism :
    ∃ L : Disk ≃ₜ {ν : Law // ∃ p : ℕ → ColorProbTriple,
      Tendsto (fun n => F n (p n)) atTop (𝓝 ν)}, ∀ z, (L z : Law) = diskLaw z := by
  let R (ν : Law) := ∃ p : ℕ → ColorProbTriple, Tendsto (fun n => F n (p n)) atTop (𝓝 ν)
  have hr (z) : R (diskLaw z) := by
    obtain ⟨p,_,_,hp⟩ := transfer_realize forward z
    exact ⟨p,hp⟩
  let φ := fun z => (⟨diskLaw z,hr z⟩ : Subtype R)
  have hb : Function.Bijective φ := by
    constructor
    · exact fun _ _ h => disk_injective (congrArg Subtype.val h)
    rintro ⟨ν,p,hp⟩
    obtain ⟨z,_,he⟩ := (transfer_iff forward id p ν tendsto_id).mp hp
    exact ⟨z,Subtype.ext he.symm⟩
  let e := Equiv.ofBijective φ hb
  have hc : Continuous e := (transfer_continuous forward).subtype_mk hr
  exact ⟨hc.homeoOfEquivCompactToT2,fun _ => rfl⟩

theorem transfer_infinite (p : ℕ → ColorProbTriple) :
    Tendsto (fun n => F n (p n)) atTop (𝓝 lawLInfty) ↔
      Tendsto (fun n => intensity n (p n)) atTop atTop := by
  simpa only [diskLaw,ite_true] using (transfer_at forward p 0).trans (disk_zero_iff p)

theorem transfer_finite (p : ℕ → ColorProbTriple) (a b : ℝ≥0) :
    Tendsto (fun n => F n (p n)) atTop (𝓝 (lawStepSpike a b)) ↔
      Tendsto (fun n => intensity n (p n)) atTop (𝓝 (a:ℝ)) ∧
      Tendsto (fun n => phase n (p n)) atTop (𝓝 (turn b)) := by
  obtain ⟨z,hz,hl,ht,_⟩ := disk_point a b
  simpa only [diskLaw,ite_eq_right hz,hl,ht] using
    (transfer_at forward p z).trans (polar_iff z hz p)

theorem transfer_positive (p : ℕ → ColorProbTriple) (a : ℝ≥0) (ha : 0 < a) :
    Tendsto (fun n => F n (p n)) atTop (𝓝 (lawStepSpike a 0)) ↔
      Tendsto (fun n => intensity n (p n)) atTop (𝓝 (a:ℝ)) ∧
      Tendsto (fun n => minCount n (p n)) atTop atTop := by
  rw [transfer_finite forward,NNReal.coe_zero,turn_zero]
  exact ⟨fun h => ⟨h.1,phase_minimum ha h.1 h.2⟩,fun h => ⟨h.1,minimum_phase h.1 h.2⟩⟩

theorem transfer_zero (p : ℕ → ColorProbTriple) :
    let δ : Law := ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
    lawStepSpike 0 0 = δ ∧
    (Tendsto (fun n => F n (p n)) atTop (𝓝 δ) ↔
      Tendsto (fun n => intensity n (p n)) atTop (𝓝 0) ∧
      Tendsto (fun n => phase n (p n)) atTop (𝓝 1)) ∧
    (Tendsto (fun n => intensity n (p n)) atTop (𝓝 0) →
      Tendsto (fun n => minCount n (p n)) atTop atTop →
      Tendsto (fun n => F n (p n)) atTop (𝓝 δ)) := by
  have he := transfer_finite forward p 0 0
  rw [NNReal.coe_zero,turn_zero,law_origin] at he
  exact ⟨law_origin,he,fun hi hm => he.mpr ⟨hi,minimum_phase hi hm⟩⟩

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
