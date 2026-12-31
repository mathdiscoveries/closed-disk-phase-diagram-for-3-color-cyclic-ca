/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BlockMass
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.LoopWalk

/-! # Four-site patterns in independent blocks -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing

variable {k : ℕ}

/-- Each word has two exterior quadruples and k interior ones. -/
def quad (i : Fin (k+2)) (j : Fin 4) : Fin (4*(k+2)) := ⟨4*i.val+j.val,by omega⟩

theorem quad_inj : Function.Injective (Function.uncurry (quad (k := k))) := by
  rintro ⟨i,j⟩ ⟨r,s⟩ he
  have h := congrArg Fin.val he
  simp only [Function.uncurry_apply_pair,quad] at h
  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

/-- The two possible orientations of a circuit through all three colors. -/
def circuits (a : Fin 3) : Set (Fin 4 → Fin 3) :=
  {![a,a+1,a+2,a],![a,a+2,a+1,a]}

/-- The two exterior quadruples fix the endpoints for concatenation and reversal. -/
def frame (a : Fin 3) (x : Fin (4*(k+2)) → Fin 3) : Prop :=
  x ∘ quad 0 = (fun _ => a) ∧ x ∘ quad (Fin.last (k+1)) = (fun _ => a)

theorem frame_mass (p : ColorProbTriple) (a : Fin 3) (A : Set (Fin 4 → Fin 3)) :
    (iidColors (4*(k+2)) p).toMeasure.real
      {x | frame a x ∧ ∀ i : Fin k, x ∘ quad i.castSucc.succ ∈ A} =
    (p.val a)^8 * ((iidColors 4 p).toMeasure.real A)^k := by
  let B := fun i : Fin (k+2) => if i.val = 0 ∨ i.val = k+1 then {(fun _ : Fin 4 => a)} else A
  have he : {x : Fin (4*(k+2)) → Fin 3 | frame a x ∧ ∀ i : Fin k, x ∘ quad i.castSucc.succ ∈ A} =
      {x | ∀ i, x ∘ quad i ∈ B i} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [Fin.forall_fin_succ]
    rw [Fin.forall_fin_succ']
    simp [B,frame,show ∀ i : Fin k, i.val ≠ k from fun i => i.isLt.ne,and_assoc,and_comm,and_left_comm]
  have hm : (iidColors 4 p).toMeasure.real {(fun _ => a)} = (p.val a)^4 := by
    rw [measureReal_def]
    change (Measure.pi _ {(fun _ : Fin 4 => a)}).toReal = _
    rw [Measure.pi_singleton]
    simp [ENNReal.toReal_ofReal (p.property.1 a)]
  rw [he,block_mass p quad quad_inj B,Fin.prod_univ_succ,Fin.prod_univ_castSucc]
  have hB (i : Fin k) : B i.castSucc.succ = A := by
    unfold B
    rw [ite_eq_right (by simp; omega)]
  simp only [hB,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp [B,hm]
  ring

theorem circuit_mass (p : ColorProbTriple) (a : Fin 3) :
    p.val a * (p.val 0 * p.val 1 * p.val 2) ≤
      (iidColors 4 p).toMeasure.real (circuits a) := by
  refine le_trans ?_ (measureReal_mono (Set.singleton_subset_iff.mpr
    (show ![a,a+1,a+2,a] ∈ circuits a from Or.inl rfl)))
  rw [measureReal_def]
  change _ ≤ (Measure.pi _ {![a,a+1,a+2,a]}).toReal
  rw [Measure.pi_singleton,ENNReal.toReal_prod]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (p.property.1 _),Fin.prod_univ_succ,Fin.prod_univ_zero]
  fin_cases a <;> norm_num [Fin.reduceAdd] <;> exact le_of_eq (by ring)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
