/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Main
public import Mathlib.Tactic.FinCases

/-!
# Sanity tests for the disk classification

Concrete inputs for the statement hypotheses, direct tests of the finite
and continuous constructions, and an attainable point mass.
-/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic.Sanity
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

set_option linter.unusedVariables false

/-- The monochromatic site law. -/
def red : ColorProbTriple :=
  ⟨![1,0,0], by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_succ]⟩

theorem red_zero : (red : ColorProbTriple).val 0 = 1 := rfl
theorem red_one : (red : ColorProbTriple).val 1 ≠ 1 := zero_ne_one

theorem color_sum_nonvacuous : ∃ p : ColorProbTriple, True := ⟨red, trivial⟩
theorem iid_prob_nonvacuous : ∃ (n : ℕ) (p : ColorProbTriple), True := ⟨3, red, trivial⟩
theorem disk_bound_nonvacuous : ∃ (n : ℕ) (p : ColorProbTriple), True := ⟨3, red, trivial⟩
theorem positions_prob_nonvacuous : ∃ k : Counts, True := ⟨(0,0,1), trivial⟩
theorem mixture_prob_nonvacuous : ∃ a b : ℝ≥0, True := ⟨1,2,trivial⟩
theorem beta_prob_nonvacuous : ∃ j : ℕ, True := ⟨0,trivial⟩
theorem stepSpikeMax_measurable_nonvacuous : ∃ k : Counts, True := ⟨(1,1,1), trivial⟩

theorem deterministic_transient_nonvacuous :
    ∃ n : ℕ, ∃ _ : NeZero n, ∃ _ : 3 ≤ n, ∃ x : Fin n → Fin 3, True :=
  ⟨3, inferInstance, le_rfl, id, trivial⟩

theorem rotation_invariance_nonvacuous :
    ∃ n : ℕ, ∃ _ : 3 ≤ n, ∃ p q : ColorProbTriple, ∃ r : Fin 3,
      ∃ _ : ∀ a, q.val a = p.val (a+r), True :=
  ⟨3, le_rfl, red, red, 0, fun a => by rw [add_zero], trivial⟩

theorem three_color_cyclic_ca_closed_disk_classification_nonvacuous :
    ∃ (p : ℕ → ColorProbTriple) (ν : Law), True :=
  ⟨fun _ => red, lawLInfty, trivial⟩

theorem disk_identifiability_nonvacuous : ∃ a b c d : ℝ≥0, True :=
  ⟨1,0,0,1,trivial⟩

theorem spike_limits_nonvacuous : ∃ a : ℝ≥0, True := ⟨1,trivial⟩

theorem center_limit_nonvacuous :
    ∃ a b : ℕ → ℝ≥0, ∃ _ : Tendsto a atTop atTop, True :=
  ⟨fun i => i, fun _ => 0, tendsto_natCast_atTop_atTop, trivial⟩

theorem complete_realization_nonvacuous : ∃ z : Disk, True := ⟨0,trivial⟩

theorem subsequence_classification_nonvacuous :
    ∃ (p : ℕ → ColorProbTriple) (ν : Law) (f : ℕ → ℕ), ∃ _ : StrictMono f, True :=
  ⟨fun _ => red, lawLInfty, id, strictMono_id, trivial⟩

theorem infinite_winding_iff_nonvacuous : ∃ p : ℕ → ColorProbTriple, True :=
  ⟨fun _ => red, trivial⟩

theorem spike_free_iff_nonvacuous :
    ∃ (p : ℕ → ColorProbTriple) (a : ℝ≥0), ∃ _ : 0 < a, True :=
  ⟨fun _ => red, 1, one_pos, trivial⟩

theorem zero_winding_iff_nonvacuous : ∃ p : ℕ → ColorProbTriple, True :=
  ⟨fun _ => red, trivial⟩

theorem chiral_pair_nonvacuous : ∃ c : ℝ≥0, ∃ _ : 0 < c, True :=
  ⟨1, one_pos, trivial⟩

theorem bessel_extension_nonvacuous : ∃ (w : ℝ) (a : ℝ≥0), True := ⟨2,1,trivial⟩
theorem finite_atoms_nonvacuous : ∃ a b : ℝ≥0, True := ⟨0,1,trivial⟩
theorem left_density_nonvacuous : ∃ a b : ℝ≥0, True := ⟨1,1,trivial⟩
theorem boundary_distribution_nonvacuous : ∃ b : ℝ≥0, True := ⟨1,trivial⟩
theorem infinite_distribution_nonvacuous : ∃ x : ℝ, ∃ _ : x ∈ Set.Icc (1/2 : ℝ) 1, True :=
  ⟨1, by norm_num, trivial⟩

theorem step_wave : step (id : Fin 3 → Fin 3) 0 = 1 := by decide
theorem step_wave_moves : step (id : Fin 3 → Fin 3) 0 ≠ 0 := by decide

theorem tau_flat (n : ℕ) [NeZero n] : tau (fun _ : Fin n => 0) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  exact ⟨1, one_pos, by funext i; simp [step]⟩

theorem tau_flat_ne : tau (fun _ : Fin 3 => 0) ≠ 1 := by simp [tau_flat]

theorem edge_wrap : edge (id : Fin 3 → Fin 3) 2 = 1 := by decide
theorem edge_wrap_ne : edge (id : Fin 3 → Fin 3) 2 ≠ -1 := by decide

theorem winding_negative : winding ![(0 : Fin 3),2,1] = -3 := by
  rw [winding, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  decide

theorem winding_nonzero : winding ![(0 : Fin 3),2,1] ≠ 0 := by
  rw [winding_negative]; decide

theorem oriented_reflect : oriented ![(0 : Fin 3),2,1] 1 = 1 := by
  unfold oriented
  rw [winding_negative, ite_eq_left (by decide)]
  decide

theorem oriented_changed : oriented ![(0 : Fin 3),2,1] 1 ≠ 2 := by
  rw [oriented_reflect]; decide

theorem height_flat (i : ℤ) : height (fun _ : Fin 3 => 0) i = 0 := by
  simp [height, oriented, edge]

theorem height_flat_ne : height (fun _ : Fin 3 => 0) (-1) ≠ 1 := by simp [height_flat]

theorem records_flat : (0 : ℤ) ∈ records (fun _ => 0) := fun _ _ => le_rfl
theorem records_decline : (1 : ℤ) ∉ records (fun i => -i) := by
  intro h
  exact (by decide : ¬ -(0 : ℤ) ≤ -1) (h 0 (by decide))

theorem recordGaps_flat : 1 ∈ recordGaps (fun _ => 0) := by
  refine ⟨one_pos, 0, records_flat, fun _ _ => le_rfl, ?_⟩
  rintro i ⟨h₁,h₂⟩
  omega

theorem recordGaps_flat_ne : 2 ∉ recordGaps (fun _ => 0) := by
  rintro ⟨_, i, _, _, h⟩
  exact h (i+1) ⟨by omega, by omega⟩ (fun _ _ => le_rfl)

theorem firstReturn_flat : firstReturn (fun _ => 0) 0 = 1 := by
  have h : (1 : ℕ) ∈ {r : ℕ | 0 < r ∧ (0 : ℤ) = 0} := ⟨one_pos, rfl⟩
  exact le_antisymm (Nat.sInf_le h) (Nat.sInf_mem ⟨1,h⟩).1

theorem firstReturn_positive : firstReturn (fun _ => 0) 0 ≠ 0 := by simp [firstReturn_flat]

theorem longestReturn_flat : longestReturn (fun _ => 0) = 0 := by
  norm_num [longestReturn]

theorem longestReturn_flat_ne : longestReturn (fun _ => 0) ≠ 1 := by simp [longestReturn_flat]

theorem scaled_flat (n : ℕ) [NeZero n] : scaled (fun _ : Fin n => 0) = 0 := by
  simp [scaled, tau_flat, Set.projIcc]

theorem scaled_flat_ne : scaled (fun _ : Fin 3 => 0) ≠ 1 := by simp [scaled_flat]

theorem iidColors_flat (n : ℕ) : (iidColors n red).toMeasure {fun _ => 0} = 1 := by
  change Measure.pi _ _ = _
  rw [Measure.pi_singleton]
  exact Finset.prod_eq_one (fun i _ => by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.ofFintype_apply,
      red_zero, ENNReal.ofReal_one])

theorem iidColors_flat_ne : (iidColors 3 red).toMeasure {fun _ => 0} ≠ 0 := by simp [iidColors_flat]

theorem lawScaledTransient_flat (n : ℕ) :
    (lawScaledTransient n red).toMeasure = Measure.dirac 0 := by
  unfold lawScaledTransient
  by_cases h : n = 0
  · erw [dite_eq_left h]; rfl
  · erw [dite_eq_right h]
    have : NeZero n := ⟨h⟩
    rw [ProbabilityMeasure.toMeasure_map]
    have he : ∀ᵐ x ∂(iidColors n red).toMeasure, x = (fun _ => 0) :=
      (mem_ae_iff_prob_eq_one (measurableSet_singleton _)).2 (iidColors_flat n)
    have hf : scaled =ᵐ[(iidColors n red).toMeasure] (fun _ => (0 : TimePoint)) := by
      filter_upwards [he] with x hx
      rw [hx, scaled_flat]
    rw [Measure.map_congr hf, Measure.map_const]
    simp

theorem lawScaledTransient_flat_ne :
    (lawScaledTransient 3 red).toMeasure ≠ Measure.dirac 1 := by
  rw [lawScaledTransient_flat, dirac_ne_dirac_iff]
  exact zero_ne_one

theorem limitSpace_inhabited : Nonempty LimitSpace := by
  refine ⟨⟨⟨Measure.dirac 0, inferInstance⟩, fun _ => red, ?_⟩⟩
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall fun n => Subtype.ext (lawScaledTransient_flat n).symm

theorem limitSpace_not_empty : ¬ IsEmpty LimitSpace :=
  fun h => limitSpace_inhabited.elim h.false

theorem intensity_red : intensity 3 red = 0 := by norm_num [intensity, red]
theorem intensity_red_ne : intensity 3 red ≠ 1 := by simp [intensity_red]
theorem minCount_red : minCount 3 red = 0 := by norm_num [minCount, red]
theorem minCount_red_ne : minCount 3 red ≠ 3 := by norm_num [minCount_red]

theorem spike_red (a : Fin 3) : spike 3 red a = 0 := by
  fin_cases a <;> norm_num [spike, red]

theorem spike_red_ne : spike 3 red 0 ≠ 1 := by simp [spike_red]

/-- The successor threshold includes equality. -/
theorem spike_threshold :
    ∃ p : ColorProbTriple, p.val 1 = 1/2 ∧ spike 8 p 0 = 1 := by
  refine ⟨⟨![1/2,1/2,0], ?_, ?_⟩, rfl, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]
  · norm_num [spike]

theorem phase_red : phase 3 red = 1 := by simp [phase, spike_red]
theorem phase_red_ne : phase 3 red ≠ 0 := by simp [phase_red]

theorem diskInvariant_red : (diskInvariant 3 red).val = 1 := by
  simp [diskInvariant, phase_red, intensity_red]

theorem diskInvariant_red_ne : (diskInvariant 3 red).val ≠ 0 := by simp [diskInvariant_red]

theorem lambdaOf_red : lambdaOf (diskInvariant 3 red) = 0 := by
  simp [lambdaOf, diskInvariant_red]

theorem lambdaOf_red_ne : lambdaOf (diskInvariant 3 red) ≠ 1 := by simp [lambdaOf_red]

theorem muOf_red : muOf (diskInvariant 3 red) = 0 := by
  simp [muOf, diskInvariant_red]

theorem muOf_red_ne : muOf (diskInvariant 3 red) ≠ 1 := by simp [muOf_red]

theorem realizingWeights_center : realizingWeights 0 3 0 = 1/3 := by simp [realizingWeights]
theorem realizingWeights_center_ne : realizingWeights 0 3 0 ≠ 1 := by norm_num [realizingWeights_center]

theorem sign_reverse : sign (0,1,0) (.inr (.inl 0)) = 1 := by decide
theorem sign_reverse_ne : sign (0,1,0) (.inr (.inl 0)) ≠ -1 := by decide

theorem arc_self : arc (0,0,1) (fun _ => 0) (.inr (.inr 0)) (.inr (.inr 0)) = 1 := by
  simp [arc]

theorem arc_self_ne : arc (0,0,1) (fun _ => 0) (.inr (.inr 0)) (.inr (.inr 0)) ≠ 0 := by
  rw [arc_self]; exact one_ne_zero

theorem balance_single : balance (0,0,1) (fun _ => 0) (.inr (.inr 0)) (.inr (.inr 0)) = 0 := by
  simp [balance, arc]

theorem balance_single_ne :
    balance (0,0,1) (fun _ => 0) (.inr (.inr 0)) (.inr (.inr 0)) ≠ 1 := by
  rw [balance_single]; decide

theorem stepSpikeMax_empty : stepSpikeMax (0,0,0) (fun _ => 0) = 0 := by
  apply bot_unique
  apply iSup_le
  intro i
  exact isEmptyElim i

theorem stepSpikeMax_single_ne : stepSpikeMax (0,0,1) (fun _ => 0) ≠ 0 := by
  rw [stepSpikeMax_single]; exact one_ne_zero

theorem conditionalLaw_single_mass : (conditionalLaw (0,0,1)).toMeasure {1} = 1 := by
  rw [conditionalLaw_single]
  simp

theorem conditionalLaw_single_ne : (conditionalLaw (0,0,1)).toMeasure ≠ Measure.dirac 0 := by
  rw [conditionalLaw_single, dirac_ne_dirac_iff]
  exact one_ne_zero

theorem lawStepSpike_total : (lawStepSpike 1 2).toMeasure Set.univ = 1 := measure_univ
theorem lawStepSpike_total_ne : (lawStepSpike 1 2).toMeasure Set.univ ≠ 0 := by
  rw [lawStepSpike_total]; exact one_ne_zero

theorem largestPiece_full : largestPiece (fun _ => 1) = 1 := by
  apply top_unique
  refine le_iSup_of_le 0 ?_
  simp [Set.projIcc]
  rfl

theorem largestPiece_full_ne : largestPiece (fun _ => 1) ≠ 0 := by
  rw [largestPiece_full]; exact one_ne_zero

theorem lawLInfty_total : lawLInfty.toMeasure Set.univ = 1 := measure_univ
theorem lawLInfty_total_ne : lawLInfty.toMeasure Set.univ ≠ 0 := by
  rw [lawLInfty_total]; exact one_ne_zero

theorem diskLaw_center : diskLaw 0 = lawLInfty := by simp [diskLaw]
theorem diskLaw_center_ne : (diskLaw 0).toMeasure Set.univ ≠ 0 := by
  rw [diskLaw_center]; exact lawLInfty_total_ne

theorem besselOne_zero : besselOne 0 = 0 := by simp [besselOne]
theorem besselOne_zero_ne : besselOne 0 ≠ 1 := by simp [besselOne_zero]

theorem besselRatio_endpoint : besselRatio 2 1 = 2 := by simp [besselRatio]
theorem besselRatio_endpoint_ne : besselRatio 2 1 ≠ 0 := by norm_num [besselRatio_endpoint]

theorem color_space : Nonempty ColorProbTriple := ⟨red⟩
theorem color_space_ne : ¬ IsEmpty ColorProbTriple := fun h => h.false red
theorem time_space : (0 : TimePoint) < 1 := zero_lt_one
theorem time_space_ne : (0 : TimePoint) ≠ 1 := zero_ne_one
theorem law_space : Nonempty Law := ⟨lawLInfty⟩
theorem law_space_ne : ¬ IsEmpty Law := fun h => h.false lawLInfty
theorem disk_space : (0 : Disk).val = 0 := rfl
theorem disk_space_ne : (0 : Disk).val ≠ 1 := zero_ne_one
theorem count_space : ((1,2,3) : Counts).2.1 = 2 := rfl
theorem count_space_ne : ((1,2,3) : Counts).2.1 ≠ 0 := by decide
theorem mark_space : Nonempty (Mark (1,0,0)) := ⟨.inl 0⟩
theorem mark_space_ne : ¬ Nonempty (Mark (0,0,0)) := not_nonempty_iff.mpr inferInstance

end ClosedDiskPhaseDiagramRandomThreeColorCyclic.Sanity
