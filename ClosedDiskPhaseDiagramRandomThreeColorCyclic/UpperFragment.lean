/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Biased

/-! # Undoing the length bias above half the initial stick -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

local notation "B" => (fun j : ℕ => betaMeasure (1/2) (((j:ℝ)+1)/2))
local notation "Q" => Measure.infinitePi B
local notation "R" => (fun (n : ℕ) (v : ℕ → ℝ) => ∏ i ∈ Finset.range n, (1 - v i))
local notation "F" => (fun (n : ℕ) (v : ℕ → ℝ) => v n * R n v)
attribute [local instance] beta_prob
local notation "clip" => Set.projIcc (0:ℝ) 1 time_order
local notation "W" => Measure.sum (fun j : ℕ =>
  Measure.map (fun v => clip (F j v)) (Measure.withDensity Q (fun v => ENNReal.ofReal (F j v))))

theorem fragments_pair {v : ℕ → ℝ} (hv : ∀ i, v i ∈ Set.Ioo (0:ℝ) 1)
    {i j : ℕ} (hij : i ≠ j) : F i v + F j v < 1 := by
  let f := fun k => F k v
  have ht (n : ℕ) : ∑ k ∈ Finset.range n, f k = 1 - R n v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [f, Finset.prod_range_succ]
      ring
  have hs : ({i,j} : Finset ℕ) ⊆ Finset.range (i+j+1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]
    omega
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hs
    (fun k _ _ => (fragment_bounds hv k).1.le)
  rw [Finset.sum_pair hij, ht] at hh
  exact hh.trans_lt (sub_lt_self _ (residue_bounds hv _).1)

theorem fragment_tail_sum {x : ℝ} (hx : 1/2 ≤ x) :
    lawLInfty.toMeasure {t | x < t.val} = ∑' j, (Q) {v | x < F j v} := by
  let A := fun j => {v | x < F j v}
  have hm (j) : MeasurableSet (A j) := measurableSet_lt measurable_const (by fun_prop)
  have hd : Pairwise (fun i j => AEDisjoint Q (A i) (A j)) := by
    intro i j hij
    apply measure_mono_null _ (ae_iff.mp stick_open)
    intro v h hv
    change x < F i v ∧ x < F j v at h
    linarith [fragments_pair hv hij]
  change (Q).map largestPiece _ = ∑' j, (Q) (A j)
  rw [Measure.map_apply largestPiece_measurable
    (measurableSet_lt measurable_const measurable_subtype_coe),
    ← measure_iUnion₀ (f := A) hd (fun j => (hm j).nullMeasurableSet)]
  apply measure_congr
  filter_upwards [stick_open] with v hv
  change (x < (largestPiece v).val) = (v ∈ ⋃ j, A j)
  rw [Set.mem_iUnion]
  apply propext
  constructor
  · obtain ⟨j,hj⟩ := (stick_attained v hv).2
    intro hu
    rw [hj] at hu
    exact ⟨j,hu⟩
  · rintro ⟨j,hj⟩
    have hl : clip (F j v) ≤ largestPiece v := le_iSup (fun k => clip (F k v)) j
    obtain ⟨ha,hb⟩ := fragment_bounds hv j
    have hc : clip (F j v) = ⟨F j v,ha.le,hb.le⟩ := Set.projIcc_of_mem _ _
    rw [hc] at hl
    exact lt_of_lt_of_le (show x < F j v from hj) hl

theorem fragment_tail_integral {x : ℝ} (hx : 1/2 ≤ x) :
    lawLInfty.toMeasure {t | x < t.val} =
    ∫⁻ y in Set.Ioc x 1, ENNReal.ofReal y⁻¹ ∂B 0 := by
  let g := {t : TimePoint | x < t.val}.indicator (fun t => ENNReal.ofReal t.val⁻¹)
  have hg : Measurable g := Measurable.indicator (by fun_prop)
    (measurableSet_lt measurable_const measurable_subtype_coe)
  have hp : lawLInfty.toMeasure {t | x < t.val} = ∫⁻ t, g t ∂W := by
    rw [fragment_tail_sum hx, biased_integral _ hg]
    refine tsum_congr fun j => ?_
    have hm : MeasurableSet {v | x < F j v} := measurableSet_lt measurable_const (by fun_prop)
    rw [← lintegral_indicator_one hm]
    apply lintegral_congr_ae
    filter_upwards [stick_open] with v hv
    obtain ⟨ha,hb⟩ := fragment_bounds hv j
    have hc : clip (F j v) = ⟨F j v, ha.le, hb.le⟩ := Set.projIcc_of_mem _ _
    change {v | x < F j v}.indicator (fun _ => (1:ℝ≥0∞)) v =
      ENNReal.ofReal (F j v) * g (clip (F j v))
    rw [hc]
    by_cases h : x < F j v
    · simp only [g, Set.indicator, Set.mem_ofPred_eq, h, ite_true]
      rw [← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one]
    · simp [g, Set.indicator, h]
  rw [hp, biased_law, lintegral_map hg continuous_projIcc.measurable,
    ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr_ae
  filter_upwards [beta_open 0] with y hy
  have hc : clip y = ⟨y, hy.1.le, hy.2.le⟩ := Set.projIcc_of_mem _ _
  rw [hc]
  simp [g, Set.indicator, hy.2.le]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
