/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ColorEvents
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Weights

/-! # Relabeling product color laws and projecting to two colors -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n] (p q : ColorProbTriple)

omit [NeZero n] in
theorem recode_iid (n : ℕ) (r : Fin 3 → Fin 3)
    (h : ∀ a, (PMF.ofFintype (fun i => ENNReal.ofReal (p.val i)) (color_sum p)).toMeasure
      (r ⁻¹' {a}) = ENNReal.ofReal (q.val a)) :
    (iidColors n p).toMeasure.map (fun x => r ∘ x) = (iidColors n q).toMeasure := by
  let μ (v : ColorProbTriple) :=
    (PMF.ofFintype (fun i => ENNReal.ofReal (v.val i)) (color_sum v)).toMeasure
  have he : (μ p).map r = μ q := by
    apply Measure.ext_of_singleton
    intro a
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
    exact (h a).trans (by simp [μ])
  change (Measure.pi (fun _ : Fin n => μ p)).map (fun x i => r (x i)) =
    Measure.pi (fun _ : Fin n => μ q)
  rw [Measure.pi_map_pi (f := fun _ => r) (fun _ => (measurable_of_finite _).aemeasurable),he]

theorem scaled_apply (S : Set TimePoint) (hs : MeasurableSet S) :
    (lawScaledTransient n p).toMeasure S = (iidColors n p).toMeasure {x | scaled x ∈ S} := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change ((iidColors (n+1) p).toMeasure.map scaled) S = _
    exact Measure.map_apply (measurable_of_finite _) hs

theorem scaled_relabel (x : Fin n → Fin 3) (r : Fin 3) :
    scaled (fun i => x i - r) = scaled x := by
  have hs (y : Fin n → Fin 3) : step (fun i => y i - r) = fun i => step y i - r := by
    funext i
    simp only [step,sub_add_eq_add_sub,sub_left_inj]
    split <;> rfl
  have hi (t : ℕ) : step^[t] (fun i => x i - r) = fun i => step^[t] x i - r := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply',ih,hs,Function.iterate_succ_apply']
  have ht : tau (fun i => x i - r) = tau x := by
    unfold tau
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq,hi,funext_iff,sub_left_inj]
  rw [scaled,ht,scaled]

theorem law_relabel (n : ℕ) (hn : 3 ≤ n) (r : Fin 3) (h : ∀ a, q.val a = p.val (a+r)) :
    lawScaledTransient n q = lawScaledTransient n p := by
  let : NeZero n := ⟨by omega⟩
  have he := recode_iid p q n (fun a => a-r) (by
    intro a
    have hs : (fun i => i-r) ⁻¹' {a} = ({a+r} : Set (Fin 3)) := by
      ext i; simp [sub_eq_iff_eq_add]
    rw [hs,h]
    simp)
  apply Subtype.ext
  apply Measure.ext
  intro S hS
  change (lawScaledTransient n q).toMeasure S = (lawScaledTransient n p).toMeasure S
  rw [scaled_apply q S hS,scaled_apply p S hS,← he,Measure.map_apply (measurable_of_finite _)
    (Set.toFinite _).measurableSet]
  congr 1
  ext x
  simp only [Set.mem_preimage,Set.mem_ofPred_eq,Function.comp_def,scaled_relabel]

theorem binary_image (n : ℕ) (h : q.val = ![1-p.val 1,p.val 1,0]) :
    (iidColors n p).toMeasure.map (fun x j => if x j = 1 then 1 else 0) =
      (iidColors n q).toMeasure := by
  apply recode_iid p q n (fun a => if a = 1 then 1 else 0)
  intro a
  rw [h]
  fin_cases a
  · have he : (fun i : Fin 3 => if i = 1 then (1:Fin 3) else 0) ⁻¹' {0} =
        ({1} : Set (Fin 3))ᶜ := by ext i; simp
    erw [he,prob_compl_eq_one_sub (measurableSet_singleton _)]
    simp [ENNReal.ofReal_sub _ (p.property.1 1)]
  · have he : (fun i : Fin 3 => if i = 1 then (1:Fin 3) else 0) ⁻¹' {1} =
        ({1} : Set (Fin 3)) := by ext i; simp
    erw [he]
    simp
  · have he : (fun i : Fin 3 => if i = 1 then (1:Fin 3) else 0) ⁻¹' {2} =
        (∅ : Set (Fin 3)) := by ext i; fin_cases i <;> simp
    erw [he]
    simp

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
