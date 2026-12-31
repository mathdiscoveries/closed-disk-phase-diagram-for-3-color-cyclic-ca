/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Definitions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The zero atom and the degenerate Poisson law -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem zero_poisson : poissonMeasure 0 = Measure.dirac 0 := by
  apply Measure.ext_of_singleton
  intro n
  cases n <;> simp [poissonMeasure_singleton]

theorem empty_law : (conditionalLaw (0,0,0)).toMeasure = Measure.dirac 0 := by
  have := circle_prob
  have he : stepSpikeMax (0,0,0) = fun _ => 0 := by
    funext x
    apply bot_unique
    apply iSup_le
    exact fun i => isEmptyElim i
  unfold conditionalLaw
  erw [ProbabilityMeasure.toMeasure_map, he, Measure.map_const]
  simp

theorem law_origin : lawStepSpike 0 0 = ⟨Measure.dirac 0, zero_dirac_prob⟩ := by
  apply Subtype.ext
  change ((poissonMeasure 0).prod ((poissonMeasure 0).prod (poissonMeasure 0))).bind
    (fun k => (conditionalLaw k).toMeasure) = Measure.dirac 0
  rw [zero_poisson, Measure.dirac_prod_dirac, Measure.dirac_prod_dirac,
    Measure.dirac_bind (measurable_of_countable _)]
  exact empty_law

theorem all_positive_iff (k : Counts) :
    (∀ i : Mark k, sign k i = 1) ↔ k.2.2 = 0 ∧ (k.1 = 0 ∨ k.2.1 = 0) := by
  constructor
  · intro h
    constructor
    · by_contra! hn
      have := h (.inr (.inr ⟨0, Nat.pos_of_ne_zero hn⟩))
      simp [sign] at this
    by_contra! hn
    by_cases hlt : k.1 < k.2.1
    · have := h (.inl ⟨0,Nat.pos_of_ne_zero hn.1⟩)
      simp [sign,hlt] at this
    have := h (.inr (.inl ⟨0,Nat.pos_of_ne_zero hn.2⟩))
    simp [sign,hlt] at this
  rintro ⟨h₁,h₂⟩ (i|i|i)
  · have hi := i.isLt
    simp [sign, show ¬ k.1 < k.2.1 by omega]
  · have hi := i.isLt
    simp [sign, show k.1 < k.2.1 by omega]
  have hi := i.isLt
  omega

theorem min_attained {ι : Type} [Finite ι] [Nonempty ι] (f : ι → TimePoint) :
    ∃ i, f i = ⨅ j, f j :=
  by
    let := Fintype.ofFinite ι
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    exact ⟨i, le_antisymm (le_iInf (fun j => hi j (Finset.mem_univ _))) (iInf_le f i)⟩

theorem zero_stop (k : Counts) (x : Mark k → ℝ) (hx : ∀ i, x i ∈ Set.Ico (0:ℝ) 1) :
    stepSpikeMax k x = 0 ↔ k.2.2 = 0 ∧ (k.1 = 0 ∨ k.2.1 = 0) := by
  rw [← all_positive_iff]
  constructor
  · intro he i
    by_contra hn
    have hp (j : Mark k) : 0 < Set.projIcc 0 1 time_order (arc k x i j) := by
      have hi := hx i
      have hj := hx j
      have hpos : 0 < arc k x i j := by
        simp only [arc]
        simp only [Set.mem_Ico] at hi hj
        split_ifs <;> linarith
      change (0:ℝ) < (Set.projIcc 0 1 time_order (arc k x i j)).val
      simp [Set.projIcc, hpos]
    have : Nonempty (Mark k) := ⟨i⟩
    have hi : (0 : TimePoint) < stepSpikeMax k x := by
      unfold stepSpikeMax
      refine lt_of_lt_of_le ?_ (le_iSup _ i)
      rw [ite_eq_right hn]
      generalize hg : (fun j : Mark k => if sign k j = 1 ∨ sign k i = 0 ∧ sign k j = 0 then
          if balance k x i j = 0 then Set.projIcc 0 1 time_order (arc k x i j) else 1 else 1) = f
      obtain ⟨j,hj⟩ := min_attained f
      rw [← hj, ← hg]
      dsimp only
      split_ifs <;> first | exact hp j | exact zero_lt_one
    rw [he] at hi
    exact lt_irrefl _ hi
  intro h
  apply bot_unique
  apply iSup_le
  intro i
  rw [ite_eq_left (h i)]
  exact le_rfl

theorem zero_conditional_mass (k : Counts) :
    (conditionalLaw k).toMeasure {0} =
      if k.2.2 = 0 ∧ (k.1 = 0 ∨ k.2.1 = 0) then 1 else 0 := by
  let μ := fun _ : Mark k => volume.restrict (Set.Ico (0:ℝ) 1)
  have : IsProbabilityMeasure (Measure.pi μ) := positions_prob k
  have hx : ∀ᵐ x ∂Measure.pi μ, ∀ i, x i ∈ Set.Ico (0:ℝ) 1 :=
    ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae (μ := μ) (i := i)).eventually
      (ae_restrict_mem measurableSet_Ico)
  change (Measure.pi μ).map (stepSpikeMax k) {0} = _
  rw [Measure.map_apply (stepSpikeMax_measurable k) (measurableSet_singleton _)]
  change Measure.pi μ (stepSpikeMax k ⁻¹' {0}) = _
  split_ifs with he
  · rw [← measure_univ (μ := Measure.pi μ)]
    apply measure_congr
    filter_upwards [hx] with x h
    exact propext (iff_of_true ((zero_stop k x h).mpr he) (Set.mem_univ _))
  rw [← measure_empty (μ := Measure.pi μ)]
  apply measure_congr
  filter_upwards [hx] with x h
  exact propext (iff_of_false (mt (zero_stop k x h).mp he) (Set.notMem_empty _))

/-- Inclusion-exclusion on the two rectangles of admissible counts. -/
theorem zero_atom (a b : ℝ≥0) :
    (lawStepSpike a b).toMeasure.real {0} =
      Real.exp (-(b:ℝ)) * (2 * Real.exp (-(a:ℝ)) - Real.exp (-2*a)) := by
  let P := (poissonMeasure a).prod ((poissonMeasure a).prod (poissonMeasure b))
  let A : Set Counts := {0} ×ˢ (Set.univ ×ˢ {0})
  let B : Set Counts := Set.univ ×ˢ ({0} ×ˢ {0})
  have h : (lawStepSpike a b).toMeasure {0} = P (A ∪ B) := by
    change P.bind (fun k => (conditionalLaw k).toMeasure) {0} = _
    rw [Measure.bind_apply (measurableSet_singleton _) (measurable_of_countable _).aemeasurable]
    have he : (fun k => (conditionalLaw k).toMeasure {0}) =
        (A ∪ B).indicator (fun _ => (1:ℝ≥0∞)) := by
      funext k
      rw [zero_conditional_mass, Set.indicator]
      simp only [A, B, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, true_and]
      split_ifs <;> first | rfl | tauto
    rw [he, lintegral_indicator (Set.to_countable _).measurableSet]
    simp
  rw [measureReal_def, h, ← measureReal_def]
  have hi : A ∩ B = ({0} : Set ℕ) ×ˢ (({0} : Set ℕ) ×ˢ ({0} : Set ℕ)) := by
    ext k; simp only [A,B,Set.mem_inter_iff,Set.mem_prod,Set.mem_singleton_iff,Set.mem_univ]; tauto
  have he := measureReal_union_add_inter (μ := P) (s := A) (Set.to_countable B).measurableSet
  rw [hi] at he
  have he' := eq_sub_of_add_eq he
  rw [he']
  simp only [A,B,P,measureReal_prod_prod,show (poissonMeasure a).real Set.univ = 1 by simp [measureReal_def],poissonMeasure_real_singleton,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, one_mul]
  rw [show -2 * (a:ℝ) = -(a:ℝ) + -(a:ℝ) by ring, Real.exp_add]
  ring

theorem zero_atom_pos (a b : ℝ≥0) : 0 < (lawStepSpike a b).toMeasure.real {0} := by
  rw [zero_atom, show -2 * (a:ℝ) = -(a:ℝ) + -(a:ℝ) by ring, Real.exp_add]
  apply mul_pos (Real.exp_pos _)
  rw [← sub_mul]
  have h : Real.exp (-(a:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr a.property)
  exact mul_pos (sub_pos.mpr (lt_of_le_of_lt h (by norm_num))) (Real.exp_pos _)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
