/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BallotSum
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SurvivalSplit

/-! # Exact bridge probabilities for independent uniform labels -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


local notation "U" => (volume.restrict (Set.Ico (0:ℝ) 1))

variable {ι : Type} [Fintype ι]

theorem survival_prob (w : ι → ℤ) (hw : ∀ i, w i ≤ 1)
    (s : Finset ι) (hd : 0 ≤ ∑ i ∈ s, w i) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Measure.pi (fun _ : ι => U) (survivalEvent w s t) =
      ENNReal.ofReal ((1-t)^s.card) * ENNReal.ofReal (wordWeight w s) := by
  have := circle_prob
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · subst s
      simp [survivalEvent,survives,wordWeight,bridgeFactor]
    let f := fun i => if w i = -1 ∨ 0 < ∑ j ∈ s, w j then wordWeight w (s.erase i) else 0
    have hf (i) (hi : i ∈ s) : 0 ≤ f i := by
      unfold f
      split
      · exact word_nonneg _ _ (erase_total w hw s hd hi ‹_›)
      exact le_rfl
    have hn : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
    have hv : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    rw [survival_decomp w s hs]
    trans ∑ i ∈ s, ENNReal.ofReal ((1-t)^s.card/s.card) * ENNReal.ofReal (f i)
    · refine Finset.sum_congr rfl fun i hi => ?_
      unfold f
      split_ifs with h
      swap
      · simp
      have hh := ih _ (Finset.erase_ssubset hi) (erase_total w hw s hd hi h)
      trans ∫⁻ y in Set.Ioi t, ENNReal.ofReal ((1-y)^(s.erase i).card) *
        ENNReal.ofReal (wordWeight w (s.erase i)) ∂U
      · apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_Ico)]
          with y hy
        exact hh y ⟨hy.1,hy.2.le⟩
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,first_uniform_integral ht,
        ← Nat.cast_add_one,Finset.card_erase_add_one hi]
    rw [← Finset.mul_sum,← ENNReal.ofReal_sum_of_nonneg hf]
    unfold f
    rw [word_recurrence w hw s hs hd, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),div_mul_eq_mul_div]
    congr 1
    field_simp

theorem survival_uniform (w : ι → ℤ) (hw : ∀ i, w i ≤ 1) (hd : 0 ≤ ∑ i, w i) :
    Measure.pi (fun _ : ι => U) {x | survives w Finset.univ x} =
      ENNReal.ofReal (wordWeight w Finset.univ) := by
  have he : {x | survives w Finset.univ x} =ᵐ[Measure.pi (fun _ : ι => U)]
      survivalEvent w Finset.univ 0 := by
    have hg : ∀ᵐ x ∂Measure.pi (fun _ : ι => U), ∀ i, x i ≠ 0 :=
      ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => U) (i := i)).eventually
        (show ∀ᵐ r ∂U, r ≠ 0 by rw [ae_iff]; simp)
    filter_upwards [uniform_locations ι,hg] with x hx h
    apply propext
    exact ⟨fun hs => ⟨fun i _ => lt_of_le_of_ne (hx.1 i).1 (h i).symm,hs⟩,fun h' => h'.2⟩
  rw [measure_congr he,survival_prob w hw _ hd 0 (by simp)]
  simp

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
