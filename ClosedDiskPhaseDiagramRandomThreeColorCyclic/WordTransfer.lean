/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.WalkBound

/-! # Summation over random supports and the limit at diverging intensity -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem support_sum (p : ColorProbTriple) (A : Set (Fin n → Fin 3)) :
    (iidColors n p).toMeasure.real A =
      ∑ S : Finset (Fin n), (iidColors n p).toMeasure.real
        {x | activeSites (runCode Finset.univ x) = S ∧ x ∈ A} := by
  let E := fun S => {x | activeSites (runCode Finset.univ x) = S ∧ x ∈ A}
  have hd : Pairwise (fun S T => Disjoint (E S) (E T)) := by
    intro S T h
    rw [Set.disjoint_left]
    exact fun x hx hy => h (hx.1.symm.trans hy.1)
  rw [← measureReal_iUnion_fintype hd (fun _ => (Set.toFinite _).measurableSet)]
  congr 1
  ext x
  simp [E]

theorem word_transfer (p : ColorProbTriple) (hn : 3 ≤ n) {ε : ℝ} (he : ε ≤ 1/4)
    {M : ℕ} (hM : 0 < M) (hi : M ≤ intensity n p) (U : Set TimePoint) (hU : MeasurableSet U)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : ∀ m : ℕ, [NeZero m] → M ≤ m →
      r ≤ 2 * ((forcingWords m ε U).card / (2:ℝ)^m)) :
    ENNReal.ofReal r ≤ (lawScaledTransient n p).toMeasure U +
      (iidColors n p).toMeasure {x | ∃ j ≤ n,
        2*ε ≤ |sampleCount p (prefixSites n j) (runCode Finset.univ x) - (j:ℝ)/n|} := by
  let μ := (iidColors n p).toMeasure
  let E := {x : Fin n → Fin 3 | ∃ j ≤ n,
        2*ε ≤ |sampleCount p (prefixSites n j) (runCode Finset.univ x) - (j:ℝ)/n|}
  let A := {x : Fin n → Fin 3 | 0 < winding x ∧ scaled x ∈ U}
  have hs : r * μ.real Eᶜ ≤ 2 * μ.real A := by
    rw [support_sum p Eᶜ,support_sum p A,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    let D := {x : Fin n → Fin 3 | activeSites (runCode Finset.univ x) = S ∧ x ∈ Eᶜ}
    by_cases hd : D.Nonempty
    · obtain ⟨x,hx,hgood⟩ := hd
      have hc (y : Fin n → Fin 3) (hy : activeSites (runCode Finset.univ y) = S) :
          ∀ j ≤ n, |sampleCount p (prefixSites n j) (runCode Finset.univ y) - (j:ℝ)/n| < 2*ε := by
        intro j hj
        have hh : sampleCount p (prefixSites n j) (runCode Finset.univ y) =
            sampleCount p (prefixSites n j) (runCode Finset.univ x) := by
          rw [sampleCount,sampleCount,hx,hy]
        rw [hh]
        exact lt_of_not_ge (fun hh' => hgood ⟨j,hj,hh'⟩)
      have hb := (abs_lt.mp (clock_size (hc x hx))).1
      rw [hx] at hb
      have hp : 0 < intensity n p := lt_of_lt_of_le (by exact_mod_cast hM) hi
      have hm : M ≤ S.card := by
        have hu : 1/2 < (S.card:ℝ) / (2*intensity n p) := by linarith
        rw [lt_div_iff₀ (by positivity)] at hu
        exact_mod_cast (show (M:ℝ) ≤ S.card by linarith)
      let : NeZero S.card := ⟨by omega⟩
      have hu := positive_slice p hn ε U (S := S) rfl hc
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
      rw [← mul_assoc]
      exact mul_le_mul (h S.card hm) (measureReal_mono fun _ hx' => hx'.1)
        measureReal_nonneg (hr.trans (h S.card hm))
    change r * μ.real D ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hd,measureReal_empty,mul_zero]
    exact mul_nonneg (by norm_num) measureReal_nonneg
  rw [measureReal_compl (Set.toFinite E).measurableSet,probReal_univ] at hs
  have hu : r ≤ μ.real {x | scaled x ∈ U} + μ.real E := by
    have hv : 2*μ.real A ≤ μ.real {x | scaled x ∈ U} := reflected_mass p U
    nlinarith [show 0 ≤ μ.real E from measureReal_nonneg]
  rw [scaled_apply p U hU]
  refine (ENNReal.ofReal_le_ofReal hu).trans ?_
  rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
    ofReal_measureReal,ofReal_measureReal]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
