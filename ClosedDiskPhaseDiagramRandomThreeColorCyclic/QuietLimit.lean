/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.EmptyBlock
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Recode
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Rare

/-! # Open-set comparison in the single-dominant-color regimes -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing

/-- Only a neighborhood of zero is needed when the projected configuration
has no high sites. -/
theorem near_zero_open {S : Set TimePoint} (hS : IsOpen S) :
    ∃ ε ∈ Set.Ioo (0:ℝ) (1/2), 0 ∈ S → ∀ t : TimePoint, t.val ≤ ε → t ∈ S := by
  by_cases hz : (0 : TimePoint) ∈ S
  · obtain ⟨δ,hδ,h⟩ := Metric.isOpen_iff.mp hS _ hz
    have hb : 0 < min δ (1/2) := by positivity
    obtain ⟨ε,hε,hε'⟩ := exists_between hb
    refine ⟨ε,⟨hε,(lt_min_iff.mp hε').2⟩,fun _ t ht => h ?_⟩
    rw [Metric.mem_ball,Subtype.dist_eq]
    change dist t.val (0:ℝ) < δ
    rw [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]
    exact ht.trans_lt (lt_min_iff.mp hε').1
  exact ⟨1/4,⟨by norm_num,by norm_num⟩,fun h => (hz h).elim⟩

theorem quiet_comparison {n : ℕ} [NeZero n] (hn : 3 ≤ n) (p : ColorProbTriple)
    (a : Fin 3) (R : (Fin n → Fin 3) → TimePoint) {S : Set TimePoint}
    (hS : IsOpen S) {ε : ℝ} (hε : ε ∈ Set.Ioo (0:ℝ) (1/2))
    (hlarge : 4 ≤ ε*n)
    (hr : ∀ x : Fin n → Fin 3,
      (∀ i, ¬ (x i = 1 ∧ x (i+1) = 2) ∧ ¬ (x i = 2 ∧ x (i+1) = 1)) →
      (∀ r : ℕ, r < ⌈(n:ℝ)/⌊ε*n/2⌋₊⌉₊ → ∃ j : ℕ, j < ⌊ε*n/2⌋₊ ∧
        x (((r:ℤ)*⌊ε*n/2⌋₊+j : ℤ) : Fin n) = a) → R x ∈ S → scaled x ∈ S) :
    (iidColors n p).toMeasure {x | R x ∈ S} ≤
      (lawScaledTransient n p).toMeasure S + (ENNReal.ofReal (2*n*p.val 1*p.val 2) +
        ENNReal.ofReal ((4/ε+1)*Real.exp (-(ε/4*(n*p.val a))))) := by
  rw [scaled_apply p _ hS.measurableSet]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add le_rfl ((measure_union_le _ _).trans
      (add_le_add (pair_failure p hn) (empty_bound p a hn hε hlarge)))))
  intro x hx
  by_cases he : ∀ i, ¬ (x i = 1 ∧ x (i+1) = 2) ∧ ¬ (x i = 2 ∧ x (i+1) = 1)
  · by_cases hb : ∀ r : ℕ, r < ⌈(n:ℝ)/⌊ε*n/2⌋₊⌉₊ → ∃ j : ℕ, j < ⌊ε*n/2⌋₊ ∧
        x (((r:ℤ)*⌊ε*n/2⌋₊+j : ℤ) : Fin n) = a
    · exact Or.inl (hr x he hb hx)
    exact Or.inr (Or.inr hb)
  exact Or.inr (Or.inl he)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
