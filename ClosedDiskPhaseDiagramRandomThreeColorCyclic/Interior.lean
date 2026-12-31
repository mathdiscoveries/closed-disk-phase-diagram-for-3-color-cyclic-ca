/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ZeroAtom
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # No interior atoms in finite Poisson mixtures -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


/-- For fixed labels the two locations have product law. -/
theorem no_difference (k : Counts) (i j : Mark k) (hij : i ≠ j) (c : ℝ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Mark k => volume.restrict (Set.Ico (0:ℝ) 1)),
      x j - x i ≠ c := by
  let μ := volume.restrict (Set.Ico (0:ℝ) 1)
  let ν := fun _ : Mark k => μ
  have : IsProbabilityMeasure μ := circle_prob
  have hi : iIndepFun (fun i : Mark k => fun x : Mark k → ℝ => x i) (Measure.pi ν) :=
    iIndepFun_pi (μ := ν) (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  let A := {t : ℝ × ℝ | t.2 - t.1 = c}
  have hm : MeasurableSet A := measurableSet_eq_fun (measurable_snd.sub measurable_fst)
    measurable_const
  have hz : μ.prod μ A = 0 := by
    rw [Measure.prod_apply hm]
    have he (u : ℝ) : Prod.mk u ⁻¹' A = {c+u} := by
      ext v; exact sub_eq_iff_eq_add
    simp [he]
  have he := (hi.indepFun hij).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  have hmap (l : Mark k) : (Measure.pi ν).map (fun x => x l) = μ :=
    (measurePreserving_eval ν l).map_eq
  rw [hmap,hmap] at he
  rw [ae_iff]
  simp only [ne_eq, not_not]
  change Measure.pi ν ((fun x : Mark k → ℝ => (x i,x j)) ⁻¹' A) = 0
  rw [← Measure.map_apply (by fun_prop) hm, he,hz]

theorem no_arc_value (k : Counts) (i j : Mark k) (c : ℝ) (hc : c ≠ 1) :
    ∀ᵐ x ∂Measure.pi (fun _ : Mark k => volume.restrict (Set.Ico (0:ℝ) 1)),
      arc k x i j ≠ c := by
  by_cases he : i = j
  · subst j
    exact ae_of_all _ fun x => by simp [arc, Ne.symm hc]
  filter_upwards [no_difference k i j he c, no_difference k i j he (c-1),
    no_difference k j i (Ne.symm he) c, no_difference k j i (Ne.symm he) (c-1)] with x h₁ h₂ h₃ h₄
  intro h
  simp only [arc] at h
  split_ifs at h <;> first | exact h₁ h | exact h₃ h | exfalso; grind

theorem max_attained {ι : Type} [Finite ι] [Nonempty ι] (f : ι → TimePoint) :
    ∃ i, f i = ⨆ j, f j := by
  let _ := Fintype.ofFinite ι
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨i, le_antisymm (le_iSup f i) (iSup_le (fun j => hi j (Finset.mem_univ _)))⟩

/-- A non-endpoint output is attained by one of the finitely many directed arcs. -/
theorem attained_arc (k : Counts) (x : Mark k → ℝ) (c : ℝ) (h₀ : c ≠ 0) (h₁ : c ≠ 1)
    (he : (stepSpikeMax k x).val = c) : ∃ i j, arc k x i j = c := by
  have hne : Nonempty (Mark k) := by
    by_contra hn
    have hh : stepSpikeMax k x = 0 := bot_unique (iSup_le (fun i => (hn ⟨i⟩).elim))
    rw [hh] at he
    exact h₀ he.symm
  have aux (f : Mark k → TimePoint) (h : (⨆ i, f i).val = c) : ∃ i, (f i).val = c := by
    obtain ⟨i,hi⟩ := max_attained f
    exact ⟨i,by rw [hi,h]⟩
  unfold stepSpikeMax at he
  obtain ⟨i,hi⟩ := aux _ he
  split_ifs at hi
  · exact (h₀ hi.symm).elim
  have aux' (f : Mark k → TimePoint) (h : (⨅ j, f j).val = c) : ∃ j, (f j).val = c := by
    obtain ⟨j,hj⟩ := min_attained f
    exact ⟨j,by rw [hj,h]⟩
  obtain ⟨j,hj⟩ := aux' _ hi
  split_ifs at hj
  · refine ⟨i,j,?_⟩
    simp only [Set.projIcc] at hj
    simp only [min_def, max_def] at hj
    split_ifs at hj <;> first | assumption | exact (h₀ hj.symm).elim | exact (h₁ hj.symm).elim
  · exact (h₁ hj.symm).elim
  · exact (h₁ hj.symm).elim

theorem finite_no_other_atoms (a b : ℝ≥0) (c : ℝ) (h₀ : c ≠ 0) (h₁ : c ≠ 1) :
    (lawStepSpike a b).toMeasure {t | t.val = c} = 0 := by
  have hm : MeasurableSet {t : TimePoint | t.val = c} :=
    measurableSet_eq_fun measurable_subtype_coe measurable_const
  have hz (k : Counts) : (conditionalLaw k).toMeasure {t | t.val = c} = 0 := by
    let μ := Measure.pi (fun _ : Mark k => volume.restrict (Set.Ico (0:ℝ) 1))
    change μ.map (stepSpikeMax k) _ = 0
    rw [Measure.map_apply (stepSpikeMax_measurable k) hm]
    have ha : ∀ᵐ x ∂μ, ∀ i j, arc k x i j ≠ c :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => no_arc_value k i j c h₁
    have h : ∀ᵐ x ∂μ, (stepSpikeMax k x).val ≠ c := by
      filter_upwards [ha] with x hx he
      obtain ⟨i,j,hij⟩ := attained_arc k x c h₀ h₁ he
      exact hx i j hij
    simp only [ae_iff, not_not, ne_eq] at h
    exact h
  unfold lawStepSpike
  erw [Measure.bind_apply hm (measurable_of_countable _).aemeasurable]
  simp [hz]

theorem cdf_at_nonatom (P : Measure TimePoint) [IsProbabilityMeasure P] (c : ℝ)
    (h : P {t | t.val = c} = 0) :
    ContinuousAt (fun x : ℝ => P.real {t | t.val ≤ x}) c := by
  let f := fun x : ℝ => {t : TimePoint | t.val ≤ x}.indicator (fun _ => (1:ℝ))
  have hm (x : ℝ) : MeasurableSet {t : TimePoint | t.val ≤ x} :=
    measurableSet_le measurable_subtype_coe measurable_const
  have he : (fun x : ℝ => P.real {t | t.val ≤ x}) = fun x => ∫ t, f x t ∂P := by
    funext x
    simp [f, integral_indicator (hm x)]
  rw [he]
  refine continuousAt_of_dominated (bound := fun _ => (1:ℝ)) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun x => (measurable_const.indicator (hm x)).aestronglyMeasurable
  · exact Eventually.of_forall fun x => ae_of_all _ fun t => by
      simp only [f,Set.indicator]; split <;> norm_num
  have ha : ∀ᵐ t ∂P, t.val ≠ c := by simpa only [ae_iff,ne_eq,not_not] using h
  filter_upwards [ha] with t ht
  rcases lt_or_gt_of_ne ht with hl|hl
  · apply (continuousAt_const (y := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hl] with x hx
    exact Set.indicator_of_mem (show t ∈ {t : TimePoint | t.val ≤ x} from le_of_lt hx) _
  apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hl] with x hx
  exact Set.indicator_of_notMem (show t ∉ {t : TimePoint | t.val ≤ x} from not_le_of_gt hx) _

theorem finite_cdf (a b : ℝ≥0) :
    ContinuousOn (fun x : ℝ => (lawStepSpike a b).toMeasure.real {t | t.val ≤ x}) (Set.Ioo 0 1) :=
  fun x hx => (cdf_at_nonatom _ x
    (finite_no_other_atoms a b x hx.1.ne' hx.2.ne)).continuousWithinAt

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
