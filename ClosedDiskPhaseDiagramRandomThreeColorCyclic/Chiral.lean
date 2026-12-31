/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.OneAtom
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Realize

/-! # The two rare-color placements at zero winding -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


/-- The two triples in the chiral example, including their exact zero
counts and limiting phases on opposite sides of the dominant color. -/
theorem chiral_coordinates (c : ℝ≥0) (hc : 0 < c) :
    ∃ p q : ℕ → ColorProbTriple,
      (∀ n : ℕ, max 3 ⌈(c : ℝ)⌉₊ ≤ n →
        (p n).val = ![1-(c : ℝ)/n, 0, (c : ℝ)/n] ∧
        (q n).val = ![1-(c : ℝ)/n, (c : ℝ)/n, 0] ∧
        intensity n (p n) = 0 ∧ intensity n (q n) = 0 ∧
        minCount n (p n) = 0 ∧ minCount n (q n) = 0) ∧
      Tendsto (fun n => phase n (p n)) atTop (𝓝 1) ∧
      Tendsto (fun n => phase n (q n)) atTop (𝓝 (turn c)) ∧
      lawStepSpike 0 c ≠ ⟨Measure.dirac 0,Measure.dirac.isProbabilityMeasure⟩ := by
  let N := max 3 ⌈(c : ℝ)⌉₊
  let v := fun n : ℕ => if N ≤ n then (c:ℝ)/n else 0
  have hv (n : ℕ) : 0 ≤ v n ∧ v n ≤ 1 := by
    unfold v
    split_ifs with hn
    · have h₀ : 3 ≤ n := le_trans (le_max_left _ _) hn
      have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
      exact ⟨by positivity, (div_le_one hp).mpr (Nat.ceil_le.mp (le_trans (le_max_right _ _) hn))⟩
    exact ⟨le_rfl,zero_le_one⟩
  let p : ℕ → ColorProbTriple := fun n =>
    ⟨![1-v n,0,v n], prob_vec (sub_nonneg.mpr (hv n).2) le_rfl (hv n).1 (by ring)⟩
  let q : ℕ → ColorProbTriple := fun n =>
    ⟨![1-v n,v n,0], prob_vec (sub_nonneg.mpr (hv n).2) (hv n).1 le_rfl (by ring)⟩
  refine ⟨p,q,?_,?_,?_,spiked_ne_origin _ _ hc⟩
  · intro n hn
    have h : v n = (c:ℝ)/n := ite_eq_left hn
    refine ⟨by simp [p,h],by simp [q,h],?_,?_,?_,?_⟩ <;>
      simp [intensity,minCount,p,q,min_eq_left (hv n).1,min_eq_right (hv n).1,
        min_eq_right (sub_nonneg.mpr (hv n).2)]
  · have hz := tendsto_const_div_atTop_nhds_zero_nat (c:ℝ)
    have hm : ∀ᶠ n : ℕ in atTop, (c:ℝ)/n < 1/2 :=
      hz.eventually (gt_mem_nhds (by norm_num))
    apply tendsto_const_nhds.congr'
    filter_upwards [hm,eventually_ge_atTop N] with n hn hN
    have h : ¬ 1-v n ≤ 1/2 := by
      rw [show v n = (c:ℝ)/n from ite_eq_left hN]
      linarith
    rw [phase_factor]
    norm_num [p,spike,h,turn_zero]
  · refine (phase_boundary q c c.property ?_).2
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [q,v,hn]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
