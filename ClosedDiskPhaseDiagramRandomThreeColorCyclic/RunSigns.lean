/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.RunCode
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Windows

/-! # Symmetry and support of the sampled steps -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n] {x : Fin n → Fin 3}

theorem code_sign (i : Fin n) : runCode ∅ (runSwap x i 2 1) i = -runCode ∅ x i := by
  simp only [runCode,length_swap,Finset.notMem_empty,ite_false]
  split
  · rename_i h
    rw [swap_inside (long_run h) (by omega) (by omega) (by omega) (by omega)]
    simp
  simp

theorem signs_mass (p : ColorProbTriple) (S : Finset (Fin n)) (A : Set (Fin n → ℤ)) :
    (iidColors n p).toMeasure.real {x | (fun i => if i ∈ S then -runCode ∅ x i
      else runCode ∅ x i) ∈ A} =
      (iidColors n p).toMeasure.real {x | runCode ∅ x ∈ A} := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [← ih,← swap_mass p i 2 1 {x | (fun j => if j ∈ S then -runCode ∅ x j
      else runCode ∅ x j) ∈ A}]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq]
    apply iff_of_eq
    congr 1
    funext j
    by_cases h : i = j
    · subst j
      simp [code_sign,hi]
    simp [code_away _ h,Ne.symm h]

theorem code_values (S : Finset (Fin n)) (i : Fin n) :
    runCode S x i = -1 ∨ runCode S x i = 0 ∨ runCode S x i = 1 := by
  unfold runCode
  split
  · rename_i h
    have ha := (long_run h).2.2.2 1 (by decide) (by omega)
    rw [Nat.cast_one] at ha
    have hb := (long_run h).2.2.2 (if i ∈ S then runLength x i-1 else 2)
      (by split <;> omega) (by split <;> omega)
    omega
  simp

theorem active_local (i : Fin n) : runCode ∅ x i ≠ 0 ↔
    x ∘ window (i-1) ∈ ({![1,2,0],![2,1,0]} : Set (Fin 3 → Fin 3)) := by
  have he : 3 ≤ runLength x i ↔ x i = 0 ∧ x (i-1) ≠ 0 ∧ x (i-2) ≠ 0 := by
    constructor
    · intro h
      have ht := long_run h
      exact ⟨ht.1,by simpa using ht.2.2.2 1 (by decide) (by omega),
        by simpa using ht.2.2.2 2 (by decide) (by omega)⟩
    rintro ⟨hi,ha,hb⟩
    obtain ⟨_,hd,hx,_⟩ := length_run hi
    by_contra! h
    rcases (by omega : runLength x i = 1 ∨ runLength x i = 2) with h|h <;>
      simp [h,ha,hb] at hx
  simp [runCode,he,funext_iff,Fin.forall_fin_succ,window,sub_sub,
    show (1:Fin n)+1=2 by ring]
  omega

/-- Sites at which the sampled path changes level. -/
def activeSites (v : Fin n → ℤ) : Finset (Fin n) := Finset.univ.filter (fun i => v i ≠ 0)

theorem active_mass (hn : 3 ≤ n) (p : ColorProbTriple) (i : Fin n) :
    (iidColors n p).toMeasure.real {x | i ∈ activeSites (runCode ∅ x)} =
      2 * (p.val 0 * p.val 1 * p.val 2) := by
  let A : Set (Fin 3 → Fin 3) := {![1,2,0],![2,1,0]}
  have he : {x | i ∈ activeSites (runCode ∅ x)} =
      (fun x : Fin n → Fin 3 => fun j => x (window (i-1) j)) ⁻¹' A := by
    ext x
    simp [activeSites,active_local,A,Function.comp_def]
  rw [he,measureReal_def,← Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
    iid_slice p _ (window_inj hn (i-1)),← measureReal_def]
  change (iidColors 3 p).toMeasure.real ({![1,2,0]} ∪ {![2,1,0]}) = _
  rw [measureReal_union (by simp) (measurableSet_singleton _),triple_mass,triple_mass]
  ring

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
