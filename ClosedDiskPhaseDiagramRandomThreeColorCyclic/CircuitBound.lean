/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Switch

/-! # A uniform lower bound for winding of a block with prescribed endpoints -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {k : ℕ} (a : Fin 3)
local notation "N" => (4*(k+2))

theorem switch_bound (p : ColorProbTriple) :
    (iidColors N p).toMeasure.real {x | frame a x ∧
      ∃ i : Fin k, x ∘ quad i.castSucc.succ ∈ circuits a} ≤
      2 * (iidColors N p).toMeasure.real {x | frame a x ∧ winding x ≠ 0} := by
  let μ := (iidColors N p).toMeasure
  let P := fun (x : Fin N → Fin 3) (i : Fin k) => x ∘ quad i.castSucc.succ ∈ circuits a
  let A := fun i : Fin k => {x | frame a x ∧ P x i ∧ ∀ j < i, ¬ P x j}
  let B := fun i => {x | x ∈ A i ∧ winding x ≠ 0}
  have hd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    rcases lt_or_gt_of_ne hij with h|h
    · exact hy.1.2.2 _ h hx.1.2.1
    exact hx.1.2.2 _ h hy.1.2.1
  have hle (i : Fin k) : μ.real (A i) ≤ 2 * μ.real (B i) := by
    let j := i.castSucc.succ
    rw [two_mul]
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (iid_perm p (flipQuad j) (B i)).le))
    intro x hx
    by_cases hw : winding x = 0
    · obtain ⟨h1,h2⟩ := flip_circuit a j x hx.2.1 hw
      refine Or.inr ⟨⟨⟨?_,?_⟩,h1,?_⟩,h2⟩
      · rw [flip_other (show (0 : Fin (k+2)) ≠ j by intro e; have hh := congrArg Fin.val e; simp [j] at hh)]
        exact hx.1.1
      · rw [flip_other (show Fin.last (k+1) ≠ j by intro e; have hh := congrArg Fin.val e; simp [j] at hh; omega)]
        exact hx.1.2
      intro l hl
      unfold P
      rw [flip_other (show l.castSucc.succ ≠ j by intro e; have hh := congrArg Fin.val e; simp [j] at hh; omega)]
      exact hx.2.2 l hl
    exact Or.inl ⟨hx,hw⟩
  have hb : (⋃ i, B i) ⊆ {x | frame a x ∧ winding x ≠ 0} := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨hi.1.1,hi.2⟩
  refine le_trans (measureReal_mono ?_) ((measureReal_iUnion_fintype_le A).trans
    ((Finset.sum_le_sum (fun i _ => hle i)).trans ?_))
  · rintro x ⟨hx,i,hi⟩
    let s := Finset.univ.filter (P x)
    obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s id ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    exact Set.mem_iUnion.mpr ⟨j,hx,(Finset.mem_filter.mp hj).2,fun l hl hp =>
      hl.not_ge (hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))⟩
  rw [← Finset.mul_sum,← measureReal_iUnion_fintype hd (fun _ => (Set.toFinite _).measurableSet)]
  exact mul_le_mul_of_nonneg_left (measureReal_mono hb) (by norm_num)

theorem circuit_bound (p : ColorProbTriple) {d : ℝ}
    (hd : d ≤ k * (p.val a * (p.val 0 * p.val 1 * p.val 2))) :
    p.val a ^ 8 * (1 - Real.exp (-d)) ≤
      2 * (iidColors N p).toMeasure.real {x | frame a x ∧ winding x ≠ 0} := by
  let μ := (iidColors N p).toMeasure
  let A := {x : Fin N → Fin 3 | frame a x ∧ ∃ i : Fin k, x ∘ quad i.castSucc.succ ∈ circuits a}
  let B := {x : Fin N → Fin 3 | frame a x ∧ ∀ i : Fin k, x ∘ quad i.castSucc.succ ∈ (circuits a)ᶜ}
  have h : μ.real {x | frame a x} ≤ μ.real A + μ.real B := by
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro x hx
    by_cases he : ∃ i : Fin k, x ∘ quad i.castSucc.succ ∈ circuits a
    · exact Or.inl ⟨hx,he⟩
    exact Or.inr ⟨hx,fun i hi => he ⟨i,hi⟩⟩
  have hf : μ.real {x | frame a x} = (p.val a)^8 := by
    simpa [μ] using frame_mass (k := k) p a Set.univ
  have hB : μ.real B ≤ p.val a ^ 8 * Real.exp (-d) := by
    let r := (iidColors 4 p).toMeasure.real (circuits a)
    unfold μ B
    rw [frame_mass]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ht : (iidColors 4 p).toMeasure.real (circuits a)ᶜ ≤ Real.exp (-r) := by
      rw [measureReal_compl (Set.toFinite _).measurableSet,probReal_univ]
      exact le_trans (le_of_eq (by unfold r; ring)) (Real.add_one_le_exp (-r))
    refine (pow_le_pow_left₀ measureReal_nonneg ht k).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_neg,neg_le_neg_iff]
    exact hd.trans (mul_le_mul_of_nonneg_left (circuit_mass p a) (Nat.cast_nonneg _))
  refine le_trans ?_ (switch_bound (k := k) a p)
  change _ ≤ μ.real A
  linarith

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
