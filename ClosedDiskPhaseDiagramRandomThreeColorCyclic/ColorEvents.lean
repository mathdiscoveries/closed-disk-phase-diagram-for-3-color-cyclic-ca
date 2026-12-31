/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Quiet
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Moments

/-! # Independent site bounds for transition and coverage events -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n] (p : ColorProbTriple)

omit [NeZero n] in
theorem pair_colors (i j : Fin n) (hij : i ≠ j) (a b : Fin 3) :
    (iidColors n p).toMeasure {x | x i = a ∧ x j = b} = ENNReal.ofReal (p.val a * p.val b) := by
  let ν := (PMF.ofFintype (fun i => ENNReal.ofReal (p.val i)) (color_sum p)).toMeasure
  let s : Finset (Fin n) := {i,j}
  let t (k : Fin n) : Set (Fin 3) := if k = i then {a} else {b}
  have he : {x : Fin n → Fin 3 | x i = a ∧ x j = b} = (s : Set (Fin n)).pi t := by
    ext x
    simp [s,t,hij.symm]
  change Measure.pi (fun _ : Fin n => ν) _ = _
  rw [he,Measure.pi_pi_finset,ENNReal.ofReal_mul (p.property.1 a)]
  simp [s,t,hij,hij.symm,ν]

theorem pair_failure (hn : 3 ≤ n) :
    (iidColors n p).toMeasure {x | ¬ ∀ i, ¬ (x i = 1 ∧ x (i+1) = 2) ∧
      ¬ (x i = 2 ∧ x (i+1) = 1)} ≤ ENNReal.ofReal (2*n*p.val 1*p.val 2) := by
  let E (i : Fin n) (a b : Fin 3) := {x : Fin n → Fin 3 | x i = a ∧ x (i+1) = b}
  have h (i : Fin n) : i ≠ i+1 := by
    have h₀ : (0 : Fin n) ≠ 1 := by
      intro he
      have := congrArg Fin.val he
      rw [Fin.val_zero,Fin.val_one',Nat.mod_eq_of_lt (by omega)] at this
      omega
    exact fun he => h₀ (add_left_cancel ((add_zero i).trans he))
  refine (measure_mono (t := ⋃ i, E i 1 2 ∪ E i 2 1) ?_).trans
    ((measure_iUnion_le _).trans ?_)
  · intro x hx
    simp only [Set.mem_ofPred_eq,not_forall] at hx
    obtain ⟨i,hi⟩ := hx
    rw [not_and_or,not_not,not_not] at hi
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  have hb (i : Fin n) : (iidColors n p).toMeasure (E i 1 2 ∪ E i 2 1) ≤
      ENNReal.ofReal (p.val 1 * p.val 2 + p.val 1 * p.val 2) := by
    apply (measure_union_le _ _).trans
    unfold E
    rw [pair_colors p _ _ (h i),pair_colors p _ _ (h i),mul_comm (p.val 2),
      ENNReal.ofReal_add (mul_nonneg (p.property.1 _) (p.property.1 _))
        (mul_nonneg (p.property.1 _) (p.property.1 _))]
  refine (ENNReal.tsum_le_tsum hb).trans ?_
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

omit [NeZero n] in
theorem miss_sites (s : Finset (Fin n)) (a : Fin 3) :
    (iidColors n p).toMeasure {x | ∀ j ∈ s, x j ≠ a} =
      ENNReal.ofReal ((1-p.val a)^s.card) := by
  let ν := (PMF.ofFintype (fun i => ENNReal.ofReal (p.val i)) (color_sum p)).toMeasure
  have he : {x : Fin n → Fin 3 | ∀ j ∈ s, x j ≠ a} =
      (s : Set (Fin n)).pi (fun _ => ({a} : Set (Fin 3))ᶜ) := by
    ext x
    simp [Set.mem_pi]
  change Measure.pi (fun _ : Fin n => ν) _ = _
  rw [he,Measure.pi_pi_finset,Finset.prod_const,prob_compl_eq_one_sub (measurableSet_singleton _),
    ENNReal.ofReal_pow (sub_nonneg.mpr (color_le p a)),
    ENNReal.ofReal_sub _ (p.property.1 a)]
  simp [ν]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
