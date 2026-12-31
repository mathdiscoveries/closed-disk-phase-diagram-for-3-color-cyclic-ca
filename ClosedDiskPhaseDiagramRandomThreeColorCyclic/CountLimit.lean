/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.RunCount
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PrefixNet

/-! # Uniform concentration of the number of sampled steps -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem count_deviation (p : ColorProbTriple) (hn : 3 ≤ n) (hp : 0 < intensity n p)
    {ε : ℝ} (he : 0 < ε) :
    (iidColors n p).toMeasure {x | ∃ j ≤ n,
        2*ε ≤ |sampleCount p (prefixSites n j) (runCode Finset.univ x) - (j:ℝ)/n|} ≤
      (↑(2*(⌊1/ε⌋₊+1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1/(2*intensity n p))/ε^2) := by
  let μ := (iidColors n p).toMeasure
  let E := {v : Fin n → ℤ | ∃ j ≤ n, 2*ε ≤ |sampleCount p (prefixSites n j) v - (j:ℝ)/n|}
  have hm : μ {x | runCode Finset.univ x ∈ E} = μ {x | runCode ∅ x ∈ E} :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _)).mp
      (code_mass p hn _ E)
  change μ {x | runCode Finset.univ x ∈ E} ≤ _
  rw [hm]
  obtain ⟨T,hT,ht,hnet⟩ := prefix_net n he
  let X := fun j x => sampleCount p (prefixSites n j) (runCode ∅ x)
  let A := fun j => {x | ε ≤ |X j x - (j:ℝ)/n|}
  refine (measure_mono (t := ⋃ j ∈ T, A j) ?_).trans ((measure_biUnion_finset_le _ _).trans ?_)
  · rintro x ⟨j,hj,h⟩
    obtain ⟨a,ha,b,hb,hl,hu,hgap⟩ := hnet j hj
    by_contra hx
    simp only [Set.mem_iUnion,A,Set.mem_ofPred_eq,not_exists,not_le] at hx
    have hl' := abs_lt.mp (hx a ha)
    have hu' := abs_lt.mp (hx b hb)
    have monX : Monotone (fun k => X k x) := by
      intro i k hik
      apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ 2*intensity n p)
      exact Nat.cast_le.mpr (Finset.card_le_card
        (Finset.inter_subset_inter (prefix_mono hik) (Finset.Subset.refl _)))
    have ht' : Monotone (fun k : ℕ => (k:ℝ)/n) :=
      fun _ _ h' => div_le_div_of_nonneg_right (Nat.cast_le.mpr h') (by positivity)
    change 2*ε ≤ |X j x - (j:ℝ)/n| at h
    have h₁ := monX hl
    have h₂ := monX hu
    have h₃ := ht' hl
    have h₄ := ht' hu
    apply h.not_gt
    apply abs_lt.mpr
    constructor <;> linarith
  refine le_trans (b := ∑ _j ∈ T, ENNReal.ofReal ((1/(2*intensity n p))/ε^2)) ?_ ?_
  · apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hx,hv⟩ := count_variance p hn hp (prefixSites n j)
    rw [prefix_card (ht j hj)] at hx
    have hX : MemLp (X j) 2 μ := (memLp_two_iff_integrable_sq (.of_discrete)).mpr Integrable.of_finite
    unfold A
    rw [← hx]
    exact (meas_ge_le_variance_div_sq hX he).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv (sq_nonneg _)))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) bot_le

theorem count_uniform {f : ℕ → ℕ} [∀ i, NeZero (f i)] {p : ℕ → ColorProbTriple}
    (hf : Tendsto f atTop atTop) (hp : Tendsto (fun i => intensity (f i) (p i)) atTop atTop)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun i => (iidColors (f i) (p i)).toMeasure {x | ∃ j ≤ f i,
      2*ε ≤ |sampleCount (p i) (prefixSites (f i) j) (runCode Finset.univ x) - (j:ℝ)/f i|})
      atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (hp.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hu := ENNReal.tendsto_ofReal (ht.div_const (ε^2))
  have hv := ENNReal.Tendsto.const_mul hu (a := (↑(2*(⌊1/ε⌋₊+1) : ℕ) : ℝ≥0∞)) (Or.inr (ENNReal.natCast_ne_top _))
  simp only [zero_div,ENNReal.ofReal_zero,mul_zero] at hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hf.eventually (eventually_ge_atTop 3),
    hp.eventually (eventually_gt_atTop 0)] with k hk hk'
  exact count_deviation _ hk hk' he

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
