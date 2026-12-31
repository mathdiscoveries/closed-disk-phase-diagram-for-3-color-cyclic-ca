/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Separated
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SurvivalLaw

/-! # Integrating out a possible final mark in a thin interval -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


local notation "U" => (volume.restrict (Set.Ico (0:ℝ) 1))
variable {ι : Type} [Fintype ι]

theorem cut_convergence (G : ℝ → Set (ι → ℝ)) (S : Set (ι → ℝ))
    (hm : ∀ ε, MeasurableSet (G ε)) (hs : MeasurableSet S)
    (h : ∀ᵐ y ∂Measure.pi (fun _ : ι => U), ∀ᶠ ε in 𝓝[>] (0:ℝ), y ∈ G ε ↔ y ∈ S) :
    Tendsto (fun ε => (Measure.pi (fun _ : ι => U)).real (G ε)) (𝓝[>] (0:ℝ))
      (𝓝 ((Measure.pi (fun _ : ι => U)).real S)) := by
  have := circle_prob
  let μ := Measure.pi (fun _ : ι => U)
  let f := fun s : Set (ι → ℝ) => s.indicator (fun _ => (1:ℝ))
  have he (s) (hs : MeasurableSet s) : μ.real s = ∫ y, f s y ∂μ := by
    simp [f,integral_indicator hs]
  change Tendsto (fun ε => μ.real (G ε)) _ (𝓝 (μ.real S))
  simp_rw [fun ε => he (G ε) (hm ε),he S hs]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall fun ε => (measurable_const.indicator (hm ε)).aestronglyMeasurable)
    (Eventually.of_forall fun ε => ae_of_all _ fun y => ?_) (integrable_const _) ?_
  · simp only [f,Set.indicator]
    split <;> norm_num
  filter_upwards [h] with y hy
  apply tendsto_const_nhds.congr'
  filter_upwards [hy] with ε hε
  simp only [f,Set.indicator,hε]

variable [DecidableEq ι]

theorem cut_mass (j : ι) (S : Set (ι → ℝ)) (hs : MeasurableSet S)
    (hind : ∀ y t, Function.update y j t ∈ S ↔ y ∈ S)
    {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1) :
    (Measure.pi (fun _ : ι => U)).real {y | 1-ε < y j ∧ y ∈ S} / ε =
      (Measure.pi (fun _ : ι => U)).real S := by
  have hm : MeasurableSet {y : ι → ℝ | 1-ε < y j ∧ y ∈ S} :=
    (measurableSet_lt measurable_const (measurable_pi_apply j)).inter hs
  let μ := Measure.pi (fun _ : ι => U)
  have hcut : Set.Ioi (1-ε) ∩ Set.Ico (0:ℝ) 1 = Set.Ioo (1-ε) 1 := by
    ext t
    simp only [Set.mem_inter_iff,Set.mem_Ioi,Set.mem_Ico,Set.mem_Ioo]
    constructor <;> intro <;> constructor <;> grind
  have ht (t : ℝ) : μ {y | 1-ε < Function.update y j t j ∧ Function.update y j t ∈ S} =
      (Set.Ioi (1-ε)).indicator (fun _ => μ S) t := by
    simp only [Function.update_self,hind,Set.indicator,Set.mem_Ioi]
    split <;> simp_all only [true_and,false_and,Set.ofPred_mem_eq,Set.ofPred_false,measure_empty]
  rw [measureReal_def,resample_coord j hm]
  change (∫⁻ t, μ {y | 1-ε < Function.update y j t j ∧ Function.update y j t ∈ S} ∂U).toReal / ε =
    (μ S).toReal
  simp_rw [ht]
  rw [lintegral_indicator measurableSet_Ioi,setLIntegral_const,Measure.restrict_apply
    measurableSet_Ioi,hcut,Real.volume_Ioo,sub_sub_cancel,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal he.le]
  field_simp

omit [Fintype ι] in
theorem clear_update (j : ι) (ε : ℝ) (y : ι → ℝ) (t : ℝ) :
    clearCut j ε (Function.update y j t) ↔ clearCut j ε y := by
  unfold clearCut
  apply and_congr
  · exact forall_congr' fun i => forall_congr' fun h => by rw [Function.update_of_ne h]
  exact forall_congr' fun i => forall_congr' fun l => forall_congr' fun hi =>
    forall_congr' fun hl => by rw [Function.update_of_ne hi,Function.update_of_ne hl]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
