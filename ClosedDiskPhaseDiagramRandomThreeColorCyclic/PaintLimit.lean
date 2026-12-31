/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PaintBound
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.GapProbability
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # The rare-color limit with a fixed number of occupied cells -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


local notation "U" => (volume.restrict (Set.Ico (0:ℝ) 1))

theorem rare_weight_limit (c : ℝ≥0) (m : ℕ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((1-(c:ℝ)/n)^n * (c:ℝ)^m / m.factorial))
      atTop (𝓝 ((poissonMeasure c) {m})) := by
  rw [poissonMeasure_singleton]
  apply ENNReal.tendsto_ofReal
  simpa only [neg_div,sub_eq_add_neg] using
    (((Real.tendsto_one_add_div_pow_exp (-(c:ℝ))).mul_const ((c:ℝ)^m)).div_const
      (m.factorial:ℝ))

theorem paint_open_limit (a : Fin 3) (ha : a ≠ 0) (m : ℕ) {S : Set TimePoint} (hS : IsOpen S)
    (T : (n : ℕ) → Finset (Mark (0,0,m) → Fin (n+1)))
    (hT : ∀ n (u : Mark (0,0,m) → Fin (n+1)), Function.Injective u → scaled (paint a u) ∈ S → u ∈ T n) :
    (if a = 1 then (conditionalLaw (0,0,m)).toMeasure S else (Measure.dirac 0) S) ≤
      liminf (fun n => (Measure.pi fun _ : Mark (0,0,m) => U)
        (⋃ u ∈ T n, Set.univ.pi fun i => cell (u i))) atTop := by
  let μ := Measure.pi fun _ : Mark (0,0,m) => U
  let F : (Mark (0,0,m) → ℝ) → TimePoint := if a = 1 then stepSpikeMax (0,0,m) else fun _ => 0
  let E := fun n => ⋃ u ∈ T n, Set.univ.pi fun i => cell (u i)
  have hm (n) : MeasurableSet (E n) :=
    MeasurableSet.biUnion (T n).countable_toSet (fun u _ =>
      MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  have he : (if a = 1 then (conditionalLaw (0,0,m)).toMeasure S else (Measure.dirac 0) S) =
      μ (F ⁻¹' S) := by
    unfold F
    split
    · change (μ.map (stepSpikeMax (0,0,m))) S = _
      rw [Measure.map_apply (stepSpikeMax_measurable _) hS.measurableSet]
    have : IsProbabilityMeasure μ := positions_prob (0,0,m)
    rw [Measure.dirac_apply' _ hS.measurableSet]
    by_cases h : (0 : TimePoint) ∈ S <;> simp [h]
  let G := fun n => (E n).indicator (fun _ => (1:ℝ≥0∞))
  have hG (n) : Measurable (G n) := measurable_const.indicator (hm n)
  have hF : Measurable F := by
    unfold F
    split
    · exact stepSpikeMax_measurable _
    exact measurable_const
  have hE (n) : μ (E n) = ∫⁻ x, G n x ∂μ := by
    simp only [G,lintegral_indicator (hm n),setLIntegral_const,one_mul]
  rw [he]
  change _ ≤ liminf (fun n => μ (E n)) atTop
  simp only [hE]
  rw [← one_mul (μ _),← setLIntegral_const,
    ← lintegral_indicator (hS.measurableSet.preimage hF)]
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le hG)
  filter_upwards [uniform_locations (Mark (0,0,m))] with g hg
  by_cases h : F g ∈ S
  swap
  · simp [h]
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hS _ h
  refine le_liminf_of_le (h := ?_)
  have ht := tendsto_add_atTop_nat 1
  filter_upwards [ht.eventually (separated_cells g hg.2),
    ht.eventually (eventually_ge_atTop 3),
    ht.eventually ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).eventually
      (gt_mem_nhds hε))] with n hs hn hd
  choose u hu using fun i => cells_cover (n+1) (hg.1 i)
  specialize hs u hu
  have hi : Function.Injective u := by
    intro i j hij
    by_contra he'
    have := hs i j he'
    rw [hij] at this
    omega
  have hv : scaled (paint a u) ∈ S := by
    apply hb
    change dist (scaled (paint a u)).val (F g).val < ε
    rw [Real.dist_eq]
    refine lt_of_le_of_lt ?_ hd
    by_cases ha' : a = 1
    · subst a
      exact paint_gap hn hg.1 hu hi
    have he' : a = 2 := by omega
    subst a
    exact paint_low hn hs
  have hmem : g ∈ E n := Set.mem_iUnion₂.mpr ⟨u,hT n u hi hv,fun i _ => hu i⟩
  simp [h,G,hmem]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
