/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.GapProbability
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Coverage

/-! # Circle coverage for a fixed sample size -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem conditional_coverage (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    (conditionalLaw (0,0,n)).toMeasure.real {t | t.val ≤ x} =
    ∑ j ∈ Finset.range ⌈1/x⌉₊, (n.choose j : ℝ) * ((-1:ℝ)^j * (1-j*x)^(n-1)) := by
  let k : Counts := (0,0,n)
  let μ := Measure.pi (fun _ : Mark k => volume.restrict (Set.Ico (0:ℝ) 1))
  have : IsProbabilityMeasure μ := positions_prob k
  let E := fun i : Mark k => {f | ∀ j, x < arc k f i j}
  have hm (i) : MeasurableSet (E i) := by
    unfold E
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => measurableSet_lt measurable_const ?_
    have hd : Measurable (fun f : Mark k → ℝ =>
        if k.1 < k.2.1 then f i - f j else f j - f i) := by
      split_ifs <;> fun_prop
    exact Measurable.ite (measurableSet_lt measurable_const hd) hd (measurable_const.add hd)
  let g := fun j : ℕ => (ENNReal.ofReal (1-j*x) ^ (n-1)).toReal
  have hg (A : Finset (Mark k)) : μ.real {w | ∀ i ∈ A, w ∈ E i} = g A.card :=
    congrArg ENNReal.toReal (gap_probability n A hx)
  have he := avoid_events μ E hm g hg
  rw [show Fintype.card (Mark k) = n by simp [k, Mark]] at he
  trans μ.real {w | ¬∃ i, w ∈ E i}
  · change (μ.map (stepSpikeMax k)).real {t | t.val ≤ x} = _
    rw [measureReal_def, measureReal_def, Measure.map_apply (stepSpikeMax_measurable k)
      (measurableSet_le measurable_subtype_coe measurable_const)]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [uniform_locations (Mark k)] with f hf
    exact propext (max_gap hf.1 hx)
  rw [he]
  apply Finset.sum_congr_of_eq_on_inter
  · intro j hj hj'
    have hu : 1 ≤ j*x := (div_le_iff₀ hx.1).mp (Nat.ceil_le.mp
      (le_of_not_gt (mt Finset.mem_range.mpr hj')))
    have hn : n-1 ≠ 0 := by
      have hge : 1 < j := by
        by_contra! hj₁
        have : (j:ℝ) ≤ 1 := by exact_mod_cast hj₁
        linarith [mul_le_mul_of_nonneg_right this hx.1.le,hx.2]
      have := Finset.mem_range.mp hj
      omega
    simp [g, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hu), zero_pow hn]
  · intro j _ hj
    simp [Nat.choose_eq_zero_of_lt (show n < j by simp at hj; omega)]
  intro j _ hj
  have hu : j*x < 1 := (lt_div_iff₀ hx.1).mp (Nat.lt_ceil.mp (Finset.mem_range.mp hj))
  simp [g,ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr hu.le)]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
