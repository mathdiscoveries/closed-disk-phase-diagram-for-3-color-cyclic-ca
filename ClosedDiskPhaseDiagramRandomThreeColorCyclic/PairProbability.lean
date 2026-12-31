/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PairWeight

/-! # Uniform pivot probabilities in terms of the endpoint weights -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

variable {k : Counts} (p : Mark k) (j : {i // i ≠ p})
local notation "A" => {i // i ≠ p}
local notation "W" => (fun i : A => sign k (Subtype.val i))
local notation "U" => (volume.restrict (Set.Ico (0:ℝ) 1))

theorem active_survival (hz : ∑ i ∈ active p j, W i = 0) :
    (Measure.pi (fun _ : A => U)).real {y | survives W (active p j) y} =
      wordWeight W (active p j) := by
  have he : {x | survives W (active p j) x} =ᵐ[Measure.pi (fun _ : A => U)]
      survivalEvent W (active p j) 0 := by
    have hg : ∀ᵐ x ∂Measure.pi (fun _ : A => U), ∀ i, x i ≠ 0 :=
      ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : A => U) (i := i)).eventually
        (show ∀ᵐ r ∂U, r ≠ 0 by rw [ae_iff]; simp)
    filter_upwards [uniform_locations A,hg] with x hx h
    apply propext
    exact ⟨fun hs => ⟨fun i _ => lt_of_le_of_ne (hx.1 i).1 (h i).symm,hs⟩,fun h' => h'.2⟩
  have hw (i : A) : sign k i.val ≤ 1 := by
    have := sign_cases k i.val
    omega
  rw [measureReal_def,measure_congr he,survival_prob W hw _ hz.ge 0 (by simp)]
  simp [ENNReal.toReal_ofReal (word_nonneg W _ hz.ge)]

theorem pair_probability :
    (Measure.pi (fun _ : A => U)).real (pairOrders p j) =
      pairWeight k (sign k p) (sign k j.val) := by
  have ht := active_sum p j (fun i => i) (by simp)
  simp only [nsmul_eq_mul,mul_one,mul_neg,mul_zero,add_zero] at ht
  have h : (↑(max k.1 k.2.1) : ℤ) - (min k.1 k.2.1 : ℕ) = sign k p + sign k j.val ↔
      ∑ i ∈ active p j, sign k i.val = 0 := by omega
  unfold pairWeight
  simp only [h]
  split
  · next hs =>
      rw [← active_weight p j hs.1 hs.2,← active_survival p j hs.2]
      simp [pairOrders,hs.1,hs.2]
  next hs =>
    have he : pairOrders p j = ∅ := Set.eq_empty_of_forall_notMem
      (fun _ h' => hs ⟨h'.1,h'.2.1⟩)
    simp [he]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
