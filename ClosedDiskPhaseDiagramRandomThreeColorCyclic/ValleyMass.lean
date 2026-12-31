/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Valley
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Recode

/-! # A uniform lower bound on the probability of a macroscopic transient -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem large_color (p : ColorProbTriple) : ∃ a, 1/3 ≤ p.val a := by
  by_contra! h
  have hh := p.property.2
  rw [Fin.sum_univ_three] at hh
  linarith [h 0,h 1,h 2]

theorem valley_mass {n : ℕ} (hn : 120 ≤ n) (p : ColorProbTriple) {d : ℝ}
    (hd : 0 < d) (hi : d ≤ intensity n p) :
    ((1/3)^8 * (1 - Real.exp (-(d/240))) / 8)^5 ≤
      (lawScaledTransient n p).toMeasure.real {t | 1/20 ≤ t.val} := by
  let : NeZero n := ⟨by omega⟩
  let k := n/40
  let m := 4*(k+2)
  have hm : 5*m ≤ n := by unfold m k; omega
  have hm' : n ≤ 20*m := by unfold m k; omega
  obtain ⟨a,ha⟩ := large_color p
  have hk : (n:ℝ) ≤ 80*k := by exact_mod_cast (show n ≤ 80*k by unfold k; omega)
  have hd' : d/240 ≤ k * (p.val a * (p.val 0 * p.val 1 * p.val 2)) := by
    have he : (n:ℝ) ≤ 240 * (k * p.val a) := by
      nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) k)]
    have h0 := p.property.1 0
    have h1 := p.property.1 1
    have h2 := p.property.1 2
    unfold intensity at hi
    linarith [mul_le_mul_of_nonneg_right he
      (show 0 ≤ p.val 0 * p.val 1 * p.val 2 by positivity)]
  let μ := (iidColors m p).toMeasure
  let B := {y : Fin m → Fin 3 | downLoop a y}
  obtain ⟨v,hl,hu⟩ := finite_median μ B excess
  let A := fun i : Fin 5 => {y | y ∈ B ∧ (if i = 2 then excess y ≤ v else v ≤ excess y)}
  let D := (1/3)^8 * (1 - Real.exp (-(d/240))) / 8
  have he : 0 < 1 - Real.exp (-(d/240)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hD : D ≤ μ.real B / 2 := by
    have h := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha 8)
      he.le).trans (descent_mass p a hd')
    change _ ≤ 4 * μ.real B at h
    unfold D
    linarith
  have hA (i : Fin 5) : D ≤ μ.real (A i) := by
    by_cases h : i = 2
    · simpa only [A,ite_eq_left h] using hD.trans hl
    simpa only [A,ite_eq_right h] using hD.trans hu
  have hs : MeasurableSet {t : TimePoint | 1/20 ≤ t.val} :=
    (isClosed_le continuous_const continuous_subtype_val).measurableSet
  rw [Measure.real,scaled_apply p _ hs]
  calc
    D^5 = ∏ _i : Fin 5, D := by simp
    _ ≤ ∏ i, μ.real (A i) :=
      Finset.prod_le_prod₀ (fun _ _ => by unfold D; positivity) (fun i _ => hA i)
    _ = _ := (block_mass p _ (five_disjoint hm) A).symm
    _ ≤ _ := by
      refine measureReal_mono ?_
      intro x hx
      have h3 : 3 ≤ n := by omega
      have ht := valley_time h3 x (valley hm (x := x) (a := a) (v := v) hx)
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,heq⟩ := deterministic_transient n h3 x
      change 1/20 ≤ (scaled x).val
      rw [heq,le_div_iff₀ (by positivity)]
      have hnm : (n:ℝ) ≤ 20*(2*(tau x:ℝ)) := by
        exact_mod_cast (show n ≤ 20*(2*tau x) by omega)
      linarith

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
