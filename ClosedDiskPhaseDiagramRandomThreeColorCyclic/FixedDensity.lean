/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PairEvent

/-! # First-order probability of a near-full turn at fixed counts -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

variable (k : Counts)
local notation "U" => (volume.restrict (Set.Ico (0:ℝ) 1))
local notation "D" => (Σ p : Mark k, {i // i ≠ p})
local notation "volMark" => (Measure.pi (fun _ : Mark k => U))

theorem near_measurable (ε : ℝ) : MeasurableSet ({t : TimePoint | 1-ε < t.val ∧ t.val < 1}) :=
  (measurableSet_lt measurable_const measurable_subtype_coe).inter
    (measurableSet_lt measurable_subtype_coe measurable_const)

theorem near_map (ε : ℝ) :
    (conditionalLaw k).toMeasure.real ({t : TimePoint | 1-ε < t.val ∧ t.val < 1}) = (volMark).real (stepSpikeMax k ⁻¹' {t : TimePoint | 1-ε < t.val ∧ t.val < 1}) := by
  change ((volMark).map (stepSpikeMax k)).real ({t : TimePoint | 1-ε < t.val ∧ t.val < 1}) = _
  rw [measureReal_def,Measure.map_apply (stepSpikeMax_measurable k) (near_measurable ε)]
  rfl

theorem lower_pairs {ε : ℝ} (he : 0 < ε) (hu : ε < 1/4) :
    ∑ q : D, (volMark).real (pairEvent q.1 q.2 false ε) / ε ≤ (conditionalLaw k).toMeasure.real ({t : TimePoint | 1-ε < t.val ∧ t.val < 1}) / ε := by
  have := circle_prob
  let F := fun q : D => pairEvent q.1 q.2 false ε
  have hd : Set.Pairwise (↑(Finset.univ : Finset D))
      (fun i j => AEDisjoint volMark (F i) (F j)) := by
    rintro ⟨p,j⟩ _ ⟨b,c⟩ _ h
    change volMark (pairEvent p j false ε ∩ pairEvent b c false ε) = 0
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [uniform_locations (Mark k)] with x hx
    rintro ⟨⟨hj,_,hc⟩,hb,_⟩
    obtain ⟨rfl,hc'⟩ := isolated_arc hx.1 hx.2 p j he hu hj hc b c.val c.property.symm hb
    exact h (congrArg (Sigma.mk b) (Subtype.ext hc'.symm))
  rw [← Finset.sum_div,near_map]
  apply div_le_div_of_nonneg_right _ he.le
  have hm (q : D) (_ : q ∈ Finset.univ) : NullMeasurableSet (F q) volMark :=
    (pairEvent_measurable q.1 q.2 false ε).nullMeasurableSet
  change ∑ q, (volMark).real (F q) ≤ _
  rw [← measureReal_biUnion_finset₀ hd hm]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [uniform_locations (Mark k)] with x hx
  simp only [Set.mem_iUnion,Finset.mem_univ,exists_prop,true_and]
  rintro ⟨⟨p,j⟩,hj,hs,hc⟩
  exact (orders_long p j hx.1 hx.2 he hu hj hc).mpr hs

theorem upper_pairs {ε : ℝ} (he : 0 < ε) (hu : ε < 1/4) :
    (conditionalLaw k).toMeasure.real ({t : TimePoint | 1-ε < t.val ∧ t.val < 1}) / ε ≤
      ∑ q : D, (volMark).real (pairEvent q.1 q.2 true ε) / ε := by
  have := circle_prob
  let F := fun q : D => pairEvent q.1 q.2 true ε
  rw [← Finset.sum_div,near_map]
  apply div_le_div_of_nonneg_right _ he.le
  refine le_trans ?_ (measureReal_iUnion_fintype_le (μ := volMark) F)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [uniform_locations (Mark k)] with x hx
  intro h
  change 1-ε < (stepSpikeMax k x).val ∧ (stepSpikeMax k x).val < 1 at h
  obtain ⟨p,b,hb⟩ := attained_arc k x _ (by linarith : (stepSpikeMax k x).val ≠ 0) h.2.ne rfl
  have hn : b ≠ p := by
    rintro rfl
    exact h.2.ne (hb.symm.trans (by simp [arc]))
  let j : {i // i ≠ p} := ⟨b,hn⟩
  have hj : 1-ε < arc k x p j.val := h.1.trans_eq hb.symm
  refine Set.mem_iUnion.mpr ⟨⟨p,j⟩,hj,?_⟩
  change (fun i : {i // i ≠ p} => arc k x p i.val) ∈ pairOrders p j ∪ {y | clearCut j ε y}ᶜ
  exact or_iff_not_imp_right.mpr fun hc =>
    (orders_long p j hx.1 hx.2 he hu hj (not_not.mp hc)).mp h

theorem fixed_density :
    Tendsto (fun ε => (conditionalLaw k).toMeasure.real ({t : TimePoint | 1-ε < t.val ∧ t.val < 1}) / ε) (𝓝[>] (0:ℝ))
      (𝓝 (∑ q : D, (Measure.pi (fun _ : {i // i ≠ q.1} => U)).real (pairOrders q.1 q.2))) := by
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < 1/4 :=
    Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_finsetSum Finset.univ (fun q _ => pair_limit q.1 q.2 false))
    (tendsto_finsetSum Finset.univ (fun q _ => pair_limit q.1 q.2 true))
    (hh.mono fun _ h => lower_pairs k h.1 h.2)
    (hh.mono fun _ h => upper_pairs k h.1 h.2)

theorem fixed_density_bound {ε : ℝ} (he : 0 < ε) (hu : ε < 1/4) :
    (conditionalLaw k).toMeasure.real ({t : TimePoint | 1-ε < t.val ∧ t.val < 1}) / ε ≤
      ((k.1:ℝ) + k.2.1 + k.2.2)^2 := by
  have := circle_prob
  refine (upper_pairs k he hu).trans ?_
  calc
    _ ≤ ∑ _ : D, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro q _
      rw [pair_ratio q.1 q.2 true he (by linarith)]
      exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
    _ = (Fintype.card D : ℝ) := by simp
    _ ≤ (Fintype.card (Mark k × Mark k) : ℝ) := by
      let f := fun q : D => (q.1,q.2.val)
      have hf : Function.Injective f := by
        rintro ⟨p,j⟩ ⟨b,c⟩ h
        obtain ⟨rfl,hc⟩ := Prod.mk.inj h
        exact congrArg (Sigma.mk p) (Subtype.ext hc)
      exact_mod_cast Fintype.card_le_of_injective f hf
    _ = _ := by simp [Mark,add_assoc,pow_two]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
