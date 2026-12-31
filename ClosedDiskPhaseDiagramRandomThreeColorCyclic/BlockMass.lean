/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Conditioning
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ColorEvents

/-! # Independent equally sized blocks of sites -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem iid_slice {n : ℕ} {ι : Type} [Fintype ι] (p : ColorProbTriple)
    (e : ι → Fin n) (he : Function.Injective e) :
    (iidColors n p).toMeasure.map (fun x i => x (e i)) =
      Measure.pi (fun _ : ι => (PMF.ofFintype (fun j => ENNReal.ofReal (p.val j))
        (color_sum p)).toMeasure) := by
  let ν := (PMF.ofFintype (fun j => ENNReal.ofReal (p.val j)) (color_sum p)).toMeasure
  have hi : iIndepFun (fun k : Fin n => fun x : Fin n → Fin 3 => x k)
      (iidColors n p).toMeasure :=
    iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ => id)
      (fun _ => measurable_id.aemeasurable)
  rw [(hi.precomp he).map_fun_eq_pi_map (fun _ => (measurable_of_finite _).aemeasurable)]
  exact congrArg Measure.pi (funext fun i => (measurePreserving_eval (fun _ : Fin n => ν) (e i)).map_eq)

theorem block_mass {n m k : ℕ} (p : ColorProbTriple)
    (e : Fin k → Fin m → Fin n) (he : Function.Injective (Function.uncurry e))
    (A : Fin k → Set (Fin m → Fin 3)) :
    (iidColors n p).toMeasure.real {x | ∀ i, x ∘ e i ∈ A i} =
      ∏ i, (iidColors m p).toMeasure.real (A i) := by
  let μ := (iidColors n p).toMeasure
  let ν := (iidColors m p).toMeasure
  let E := fun x : Fin n → Fin 3 => fun i => x ∘ e i
  have hm : μ.map E = Measure.pi (fun _ : Fin k => ν) := by
    apply Measure.ext_of_singleton
    intro w
    have eq : μ.map E {w} =
        (μ.map (fun x j => x (Function.uncurry e j))) {Function.uncurry w} := by
      rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _),
        Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
      congr 1
      ext x
      simp only [Set.mem_preimage,Set.mem_singleton_iff,funext_iff,Prod.forall,E,
        Function.comp_apply,Function.uncurry_apply_pair]
    rw [eq,iid_slice p _ he,Measure.pi_singleton,Measure.pi_singleton,Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    change _ = Measure.pi (fun _ : Fin m => (PMF.ofFintype (fun j => ENNReal.ofReal (p.val j)) (color_sum p)).toMeasure) {w i}
    rw [Measure.pi_singleton]; rfl
  have hA : {x | ∀ i, x ∘ e i ∈ A i} = E ⁻¹' Set.univ.pi A := by
    ext x
    simp [Set.mem_pi,E]
  change μ.real _ = ∏ i, ν.real (A i)
  rw [hA,measureReal_def,← Measure.map_apply (measurable_of_finite _)
    (Set.toFinite _).measurableSet,hm,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

theorem iid_perm {n : ℕ} (p : ColorProbTriple) (e : Equiv.Perm (Fin n))
    (A : Set (Fin n → Fin 3)) :
    (iidColors n p).toMeasure.real {x | x ∘ e ∈ A} = (iidColors n p).toMeasure.real A := by
  have h : (iidColors n p).toMeasure.map (fun x => x ∘ e) = (iidColors n p).toMeasure :=
    iid_slice p e e.injective
  have hA := congrArg (fun μ : Measure (Fin n → Fin 3) => μ A) h
  rw [Measure.map_apply (measurable_of_finite _) (Set.toFinite A).measurableSet] at hA
  exact congrArg ENNReal.toReal hA

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
