/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Coordinates
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

/-! # Nonnegativity and normalization at every size -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem prob_vec {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x+y+z = 1) : (∀ a, 0 ≤ ![x,y,z] a) ∧ ∑ a, ![x,y,z] a = 1 := by
  constructor
  · intro a; fin_cases a <;> assumption
  simpa [Fin.sum_univ_three] using h

theorem weights_valid (z : Disk) (n : ℕ) : (∀ a, 0 ≤ realizingWeights z n a) ∧
    ∑ a, realizingWeights z n a = 1 := by
  have hu : (∀ _ : Fin 3, (0:ℝ) ≤ 1/3) ∧ ∑ _ : Fin 3, (1:ℝ)/3 = 1 := by
    norm_num [Fin.sum_univ_three]
  have ha := (lambdaOf z).property
  have hb := (muOf z).property
  simp only [realizingWeights]
  split_ifs with hz hl hcut hm hcut' hcut''
  · exact hu
  · obtain ⟨hn,hb'⟩ := max_le_iff.mp hcut
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have := Nat.ceil_le.mp hb'
    apply prob_vec _ (by positivity) le_rfl (by ring)
    exact sub_nonneg.mpr ((div_le_one hn').mpr (by linarith))
  · exact prob_vec zero_le_one le_rfl le_rfl (by norm_num)
  · obtain ⟨hn,ha'⟩ := max_le_iff.mp hcut'
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have := Nat.ceil_le.mp ha'
    have hv : Real.sqrt ((lambdaOf z : ℝ)/n) ≤ 1/3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, (div_le_iff₀ hn').mpr (by linarith)⟩
    exact prob_vec (by linarith) (by positivity) (by positivity) (by ring)
  · exact hu
  · obtain ⟨hn,hc⟩ := max_le_iff.mp hcut''
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hbp := lt_of_le_of_ne hb (Ne.symm hm)
    have hq : 0 < (muOf z:ℝ) / (lambdaOf z + (muOf z:ℝ)) := by positivity
    have hc' := (div_le_iff₀ hq).mp (Nat.ceil_le.mp hc)
    apply prob_vec (by positivity) _ (by positivity)
    · field_simp
      ring
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hn').mpr
    have hc'' : 0 ≤ ((lambdaOf z : ℝ) + muOf z)^2 / muOf z := by positivity
    linarith
  · exact hu

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
