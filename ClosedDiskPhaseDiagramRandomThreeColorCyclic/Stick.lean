/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Interior
public import Mathlib.Probability.Independence.InfinitePi

/-! # Attainment and absence of atoms for the largest stick fragment -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem stick_attained (v : ℕ → ℝ) (hv : ∀ i, v i ∈ Set.Ioo (0:ℝ) 1) :
    (largestPiece v).val ∈ Set.Ioo (0:ℝ) 1 ∧
    ∃ j, (largestPiece v).val = v j * ∏ i ∈ Finset.range j, (1 - v i) := by
  let R := fun j => ∏ i ∈ Finset.range j, (1 - v i)
  let f := fun j => v j * R j
  have hR (j : ℕ) : 0 < R j := Finset.prod_pos fun i _ => sub_pos.mpr (hv i).2
  have hf (j : ℕ) : 0 < f j := mul_pos (hv j).1 (hR j)
  have ht (n : ℕ) : ∑ j ∈ Finset.range n, f j = 1 - R n := by
    induction n with
    | zero => simp [R]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [f, R, Finset.prod_range_succ]
      ring
  have hb (n : ℕ) : ∑ j ∈ Finset.range n, f j < 1 := by
    rw [ht]; exact sub_lt_self _ (hR n)
  have hi (j : ℕ) : f j < 1 := lt_of_le_of_lt
    (Finset.single_le_sum (f := f) (fun i _ => (hf i).le)
      (Finset.mem_range.mpr (Nat.lt_succ_self j))) (hb (j+1))
  have hs := summable_of_sum_range_le (fun i => (hf i).le) (fun i => (hb i).le)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (hf 0)))
  have h₀ : 0 ∈ Finset.range (N+1) := by simp
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image _ f ⟨0,h₀⟩
  have hm (i : ℕ) : f i ≤ f j := by
    by_cases h : i < N+1
    · exact hj i (Finset.mem_range.mpr h)
    exact (hN i (by omega)).le.trans (hj 0 h₀)
  have hp (i : ℕ) : Set.projIcc 0 1 time_order (f i) =
      ⟨f i, (hf i).le, (hi i).le⟩ := Set.projIcc_of_mem _ _
  have he : largestPiece v = Set.projIcc 0 1 time_order (f j) := by
    refine le_antisymm (iSup_le fun i => ?_) (le_iSup (fun i => Set.projIcc 0 1 time_order (f i)) j)
    change Set.projIcc 0 1 time_order (f i) ≤ _
    rw [hp, hp]
    exact hm i
  rw [he,hp]
  exact ⟨⟨hf j,hi j⟩,j,rfl⟩

local notation "B" => (fun j : ℕ => betaMeasure (1/2) (((j:ℝ)+1)/2))
local notation "Q" => Measure.infinitePi B

theorem stick_open : ∀ᵐ v ∂Q, ∀ i, v i ∈ Set.Ioo (0:ℝ) 1 := by
  have := beta_prob
  refine ae_all_iff.mpr fun i => (measurePreserving_eval_infinitePi B i).quasiMeasurePreserving.ae ?_
  change ∀ᵐ t ∂betaMeasure _ _, t ∈ Set.Ioo (0:ℝ) 1
  unfold betaMeasure
  have mb (a b : ℝ) : Measurable (betaPDF a b) := ENNReal.measurable_ofReal.comp (measurable_betaPDFReal a b)
  rw [ae_withDensity_iff (mb _ _)]
  exact ae_of_all _ fun t ht =>
    ⟨lt_of_not_ge fun h => ht (betaPDF_eq_zero_of_nonpos h),
      lt_of_not_ge fun h => ht (betaPDF_eq_zero_of_one_le h)⟩

/-- Use the product distribution of the remaining stick and the next independent break. -/
theorem piece_avoids (n : ℕ) (c : ℝ) (hc : c ≠ 0) :
    ∀ᵐ v ∂Q, v n * (∏ i ∈ Finset.range n, (1 - v i)) ≠ c := by
  have := beta_prob
  let X := fun i : ℕ => fun v : ℕ → ℝ => 1 - v i
  let R := ∏ i ∈ Finset.range n, X i
  have hm (i) : Measurable (X i) := by unfold X; fun_prop
  have hr : Measurable R := by
    simp only [R, Finset.prod_fn]
    fun_prop
  have hi : iIndepFun X Q := iIndepFun_infinitePi (P := B)
    (X := fun _ x => 1 - x) (by fun_prop)
  have he := (hi.indepFun_prod_range_succ hm n).map_prod_eq_prod_map_map
    hr.aemeasurable (hm n).aemeasurable
  have hz (u : ℝ) : (Q).map (X n) {u} = 0 := by
    rw [Measure.map_apply (hm n) (measurableSet_singleton _)]
    have h : X n ⁻¹' {u} = (Function.eval n : (ℕ → ℝ) → ℝ) ⁻¹' {1-u} := by
      ext v; simp [X,Function.eval]; constructor <;> intro h <;> linarith
    rw [h, ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton _),
      Measure.infinitePi_map_eval]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
  let A := {p : ℝ × ℝ | (1-p.2)*p.1 = c}
  have ma : MeasurableSet A := measurableSet_eq_fun (by fun_prop) measurable_const
  have hp : (((Q).map R).prod ((Q).map (X n))) A = 0 := by
    rw [Measure.prod_apply ma]
    have ha (r : ℝ) : ((Q).map (X n)) (Prod.mk r ⁻¹' A) = 0 := by
      refine measure_mono_null ?_ (hz (1-c/r))
      intro u hu
      change (1-u)*r = c at hu
      have hne : r ≠ 0 := by rintro rfl; simp [hc.symm] at hu
      change u = 1-c/r
      rw [← hu,mul_div_cancel_right₀ _ hne]
      ring
    simp only [ha,lintegral_zero]
  rw [← he, Measure.map_apply (hr.prodMk (hm n)) ma] at hp
  simp only [ae_iff, ne_eq, not_not]
  convert hp using 2
  ext v
  simp [A,R,X,Finset.prod_apply]

theorem center_no_atoms (c : ℝ) : lawLInfty.toMeasure {t | t.val = c} = 0 := by
  change (Q).map largestPiece _ = 0
  rw [Measure.map_apply largestPiece_measurable
    (measurableSet_eq_fun measurable_subtype_coe measurable_const)]
  have h : ∀ᵐ v ∂Q, (largestPiece v).val ≠ c := by
    by_cases h : c = 0
    · subst c
      filter_upwards [stick_open] with v hv
      exact (stick_attained v hv).1.1.ne'
    filter_upwards [stick_open, ae_all_iff.mpr (fun n => piece_avoids n c h)] with v hv ha
    obtain ⟨n,hn⟩ := (stick_attained v hv).2
    rw [hn]; exact ha n
  simp only [ae_iff, ne_eq, not_not] at h
  exact h

theorem center_open : lawLInfty.toMeasure {t | 0 < t.val ∧ t.val < 1} = 1 := by
  change (Q).map largestPiece _ = 1
  have m : MeasurableSet {t : TimePoint | 0 < t.val ∧ t.val < 1} :=
    (measurableSet_Ioo (a := (0:ℝ)) (b := 1)).preimage measurable_subtype_coe
  rw [Measure.map_apply largestPiece_measurable m]
  have := beta_product_prob
  exact (mem_ae_iff_prob_eq_one
    (m.preimage largestPiece_measurable)).mp
    (stick_open.mono fun v hv => (stick_attained v hv).1)

theorem center_continuous : Continuous (fun c : ℝ => lawLInfty.toMeasure.real {t | t.val ≤ c}) :=
  continuous_iff_continuousAt.mpr fun c => cdf_at_nonatom _ _ (center_no_atoms c)

theorem finite_ne_center (a b : ℝ≥0) : lawStepSpike a b ≠ lawLInfty := by
  intro h
  have hp := zero_atom_pos a b
  rw [h, measureReal_def, measure_mono_null (s := {(0:TimePoint)})
    (by exact Set.singleton_subset_iff.mpr rfl) (center_no_atoms 0), ENNReal.toReal_zero] at hp
  exact lt_irrefl _ hp

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
