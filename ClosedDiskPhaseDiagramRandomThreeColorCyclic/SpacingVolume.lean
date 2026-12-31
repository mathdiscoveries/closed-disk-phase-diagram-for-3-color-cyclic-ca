/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Compress
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Volume of the allowed positions after anchoring a selected start -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

variable {ι : Type} [Fintype ι]

theorem volume_injective : ∀ᵐ f : ι → ℝ, Function.Injective f := by
  have h (i j : ι) : ∀ᵐ f : ι → ℝ, f i = f j → i = j := by
    by_cases hij : i = j
    · exact ae_of_all _ fun _ _ => hij
    let s : Submodule ℝ (ι → ℝ) :=
      { carrier := {f | f i = f j}
        zero_mem' := rfl
        add_mem' := fun ha hb => congrArg₂ (· + ·) ha hb
        smul_mem' := fun c _ ha => congrArg (fun z : ℝ => c • z) ha }
    have hn : s ≠ ⊤ := by
      intro hs
      have hu : (fun k => if k = i then (1:ℝ) else 0) ∈ s := by rw [hs]; trivial
      change (if i = i then (1:ℝ) else 0) = (if j = i then 1 else 0) at hu
      simp [Ne.symm hij] at hu
    rw [ae_iff]
    exact measure_mono_null (fun f hf => by
      exact (show f i = f j from by_contra fun hn' => hf (fun hu => (hn' hu).elim)))
      (Measure.addHaar_submodule volume s hn)
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with f hf
  exact fun {i j} => hf i j

theorem injective_set : MeasurableSet {f : ι → ℝ | Function.Injective f} := by
  have he : {f : ι → ℝ | Function.Injective f} =
      ⋂ i : ι, ⋂ j : ι, {f : ι → ℝ | f i = f j → i = j} := by
    ext f
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h _ _ => @h _ _,fun h {_ _} => h _ _⟩
  rw [he]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, imp_false]
    exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

omit [Fintype ι] in
theorem rank_measurable (J : Finset ι) : Measurable (beforeCount J) := by
  apply Measurable.of_eval
  intro i
  have he : (fun f => beforeCount J f i) =
      fun f => ∑ j ∈ J, if f j < f i then (1:ℕ) else 0 := by
    funext f
    simp [beforeCount, Finset.sum_boole]
  rw [he]
  exact Finset.measurable_fun_sum _ fun j _ =>
    Measurable.ite (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
      measurable_const measurable_const

theorem rank_split (J : Finset ι) (S : Set (ι → ℝ))
    (hm : ∀ r, MeasurableSet {f | f ∈ S ∧ beforeCount J f = r}) :
    volume S = ∑' r, volume {f | f ∈ S ∧ beforeCount J f = r} := by
  have he : S = ⋃ r, {f | f ∈ S ∧ beforeCount J f = r} := by ext; simp
  exact (congrArg volume he).trans (measure_iUnion (fun i j hij =>
    Set.disjoint_left.mpr fun _ h₁ h₂ => hij (h₁.2.symm.trans h₂.2)) hm)

theorem spacing_measurable (J : Finset ι) {x : ℝ} (hx : 0 ≤ x) :
    MeasurableSet (spacingRegion J x) := by
  let d := 1 - ((J.card:ℝ)+1)*x
  let S := {f : ι → ℝ | Function.Injective f ∧ (∀ i, f i ∈ Set.Ioo 0 d)}
  have hm (r) : MeasurableSet {f | f ∈ S ∧ beforeCount J f = r} := by
    refine MeasurableSet.inter (injective_set.inter ?_) ((rank_measurable J)
      (measurableSet_singleton r))
    change MeasurableSet {f : ι → ℝ | ∀ i, f i ∈ Set.Ioo 0 d}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioo
  have hu : spacingRegion J x = ⋃ r, {f | f ∈ spacingRegion J x ∧ beforeCount J f = r} := by
    ext; simp
  rw [hu]
  exact MeasurableSet.iUnion fun r => by
    rw [rank_piece J hx r]
    exact (hm r).preimage (by fun_prop)

theorem spacing_volume (J : Finset ι) {x : ℝ} (hx : 0 ≤ x) :
    volume (spacingRegion J x) =
      ENNReal.ofReal (1 - ((J.card:ℝ)+1)*x) ^ Fintype.card ι := by
  let d := 1 - ((J.card:ℝ)+1)*x
  let S := {f : ι → ℝ | Function.Injective f ∧ (∀ i, f i ∈ Set.Ioo 0 d)}
  have hm (r) : MeasurableSet {f | f ∈ S ∧ beforeCount J f = r} := by
    refine MeasurableSet.inter (injective_set.inter ?_) ((rank_measurable J)
      (measurableSet_singleton r))
    change MeasurableSet {f : ι → ℝ | ∀ i, f i ∈ Set.Ioo 0 d}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioo
  have he : volume (spacingRegion J x) = volume S := by
    rw [rank_split J _ (fun r => by
      rw [rank_piece J hx r]
      exact (hm r).preimage (by fun_prop)), rank_split J S hm]
    refine tsum_congr fun r => ?_
    rw [rank_piece J hx r, measure_preimage_add]
    rfl
  have ht : S =ᵐ[volume] Set.univ.pi (fun _ : ι => Set.Ioo 0 d) := by
    filter_upwards [volume_injective (ι := ι)] with f hf
    simp [S,hf,Set.mem_pi]
  rw [he, measure_congr ht, Real.volume_pi_Ioo (a := fun _ => 0) (b := fun _ => d)]
  simp [d]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
