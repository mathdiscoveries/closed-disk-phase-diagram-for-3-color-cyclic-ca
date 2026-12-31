/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PlacementWeight
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.WindowCells
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PlacementBound
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Recode

/-! # Weak convergence in the separated finite-mark regime -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


variable {f : ℕ → ℕ} [∀ i, NeZero (f i)] {p : ℕ → ColorProbTriple}
    (hf : Tendsto f atTop atTop) (a b : ℝ≥0)
    (hi : Tendsto (fun i => intensity (f i) (p i)) atTop (𝓝 (a:ℝ)))
    (hb : Tendsto (fun i => (f i:ℝ)*((p i).val 1 ^ 2 * (p i).val 2)) atTop (𝓝 (b:ℝ)))
    (hd : Tendsto (fun i => (p i).val 2) atTop (𝓝 0))
    (hr : Tendsto (fun i => (f i:ℝ)*(p i).val 1*(p i).val 2^2) atTop (𝓝 0))
include hf hi hb hd hr

theorem marked_count_limit {L : ℕ → ℕ} (hl : ∀ᶠ i in atTop, 0 < L i ∧ 2*L i ≤ f i)
    (hm : Tendsto (fun i => (L i:ℝ)/f i) atTop (𝓝 0))
    {S : Set TimePoint} (hS : IsOpen S) (k : Counts) :
    ENNReal.ofReal ((conditionalLaw k).toMeasure.real S * countMass a b k) ≤
      liminf (fun i => (iidColors (f i) (p i)).toMeasure
        {x | x ∈ scaled ⁻¹' S ∪ gridMiss (L i) ∧ markedCounts x = k}) atTop := by
  let B := fun i => (scaled ⁻¹' S ∪ gridMiss (L i) : Set (Fin (f i) → Fin 3))
  let T := fun i => Finset.univ.filter fun u : Mark k → Fin (f i) =>
    Function.Injective (Function.uncurry (window ∘ u)) ∧
      ∀ x : Fin (f i) → Fin 3, (∀ j, marked x j ↔ ∃ l, u l = j) →
        (∀ l, jump x (u l) = label k l) → x ∈ B i
  obtain ⟨w,hw,hw'⟩ := void_lower_limit hf a b hi hb hr
  have ht := placement_weight_limit a b hi hb hd hw k
  have hu := mark_open_limit hf hl hm hS T (fun i u he hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hx⟩)
  rw [mul_comm,ENNReal.ofReal_mul (countMass_nonneg _ _ _),measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _),← ht.liminf_eq]
  refine (mul_le_mul_right hu _).trans (ENNReal.le_liminf_mul.trans ?_)
  refine liminf_le_liminf ?_
  filter_upwards [hw'] with i h
  exact placement_bound (p i) (T i) (B i) (fun _ h => (Finset.mem_filter.mp h).2.1)
    (fun _ h => (Finset.mem_filter.mp h).2.2) _ h

theorem marked_limit (hp : Tendsto (fun i => (f i:ℝ)*(p i).val 1) atTop atTop) :
    Tendsto (fun i => lawScaledTransient (f i) (p i)) atTop (𝓝 (lawStepSpike a b)) := by
  obtain ⟨L,hl,hm,hv⟩ := fine_grid hf hp
  apply tendsto_of_forall_isOpen_le_liminf'
  intro S hS
  let B := fun i => (scaled ⁻¹' S ∪ gridMiss (L i) : Set (Fin (f i) → Fin 3))
  let E := fun i (k : Counts) => {x | x ∈ B i ∧ markedCounts x = k}
  let g := fun i k => (iidColors (f i) (p i)).toMeasure (E i k)
  have he (i) : (∫⁻ k, g i k ∂Measure.count) ≤ (lawScaledTransient (f i) (p i)).toMeasure S +
      (iidColors (f i) (p i)).toMeasure (gridMiss (L i)) := by
    have hd' : Pairwise (Function.onFun Disjoint (E i)) := by
      intro j k hjk
      exact Set.disjoint_left.mpr fun _ hu hv => hjk (hu.2.symm.trans hv.2)
    have hu : ⋃ k, E i k = B i := by
      ext x
      simp [E]
    have hme (k) : MeasurableSet (E i k) := (Set.toFinite _).measurableSet
    rw [lintegral_count,scaled_apply _ _ hS.measurableSet]
    unfold g
    rw [← measure_iUnion hd' hme,hu]
    exact measure_union_le _ _
  rw [← ENNReal.liminf_add_of_right_tendsto_zero hv
    (fun i => (lawScaledTransient (f i) (p i)).toMeasure S),
    mixture_apply a b hS.measurableSet,← lintegral_count]
  refine le_trans (lintegral_mono ?_) (le_trans
    (lintegral_liminf_le (f := g) (fun _ => measurable_of_countable _))
    (liminf_le_liminf (Eventually.of_forall he)))
  intro k
  exact marked_count_limit hf a b hi hb hd hr hl hm hS k

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
