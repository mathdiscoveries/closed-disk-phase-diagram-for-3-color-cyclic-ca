/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Paint
public import Mathlib.Data.Fintype.Perm

/-! # Counting the labelings of a binary coloring -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


variable {n m : ℕ} {ι : Type} [Fintype ι] {a : Fin 3}

theorem paint_count (ha : a ≠ 0) (u : ι → Fin n) (hu : Function.Injective u) :
    (Finset.univ.filter (fun j => paint a u j = a)).card = Fintype.card ι := by
  have h : Finset.univ.filter (fun j => paint a u j = a) = Finset.univ.image u := by
    ext j
    simp [paint_mem ha]
  rw [h, Finset.card_image_of_injective _ hu, Finset.card_univ]

theorem paint_multiplicity (ha : a ≠ 0) (T : Finset (ι → Fin n))
    (hi : ∀ u ∈ T, Function.Injective u) :
    T.card ≤ (T.image (paint a)).card * (Fintype.card ι).factorial := by
  let X := T.image (paint a)
  have hex (x : X) : ∃ v ∈ T, paint a v = x.val := Finset.mem_image.mp x.property
  choose v hv he using hex
  let f : T → X := fun u => ⟨paint a u.val,Finset.mem_image_of_mem _ u.property⟩
  have hs (u : T) : ∃ σ : Equiv.Perm ι, v (f u) ∘ σ = u.val := by
    have h (i : ι) : ∃ j, v (f u) j = u.val i := by
      rw [← paint_mem ha, he]
      exact (paint_mem ha _ _).mpr ⟨i,rfl⟩
    choose g hg using h
    have hgi : Function.Injective g := fun i j e => hi _ u.property
      ((hg i).symm.trans ((congrArg (v (f u)) e).trans (hg j)))
    exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hgi),funext hg⟩
  choose σ hσ using hs
  have hj : Function.Injective (fun u : T => (f u, σ u)) := by
    intro u w h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Subtype.ext (by rw [← hσ u,← hσ w,h₁,h₂])
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_perm] using Fintype.card_le_of_injective _ hj


theorem cell_box_bound (u : ι → Fin n) :
    (Measure.pi fun _ : ι => volume.restrict (Set.Ico (0:ℝ) 1))
      (Set.univ.pi fun i => cell (u i)) ≤ ENNReal.ofReal ((1/(n:ℝ))^(Fintype.card ι)) := by
  rw [Measure.pi_pi, ENNReal.ofReal_pow (by positivity),← Finset.card_univ,
    ← Finset.prod_const]
  apply Finset.prod_le_prod
  intro i _
  refine le_trans (Measure.restrict_le_self _ ) ?_
  rw [cell,Real.volume_Ico,show ((u i).val+1:ℝ)/n - (u i).val/n = 1/n by ring]

theorem paint_mass (ha : a ≠ 0) {p : ColorProbTriple} (u : ι → Fin n)
    (hu : Function.Injective u) :
    (iidColors n p).toMeasure {paint a u} =
    ENNReal.ofReal (p.val a) ^ Fintype.card ι *
      ENNReal.ofReal (p.val 0) ^ (n - Fintype.card ι) := by
  change Measure.pi _ {paint a u} = _
  rw [Measure.pi_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.ofFintype_apply]
  rw [← Finset.prod_filter_mul_prod_filter_not _ (fun j => paint a u j = a)]
  congr 1
  · rw [← paint_count ha u hu,← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  have h : (Finset.univ.filter fun j => ¬paint a u j = a).card = n - Fintype.card ι := by
    have h' := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun j => paint a u j = a)
    rw [paint_count ha u hu,Finset.card_univ,Fintype.card_fin] at h'
    omega
  rw [← h,← Finset.prod_const]
  refine Finset.prod_congr rfl fun i hi => ?_
  have he : paint a u i = 0 := ite_eq_right (mt (paint_mem ha u i).mpr (Finset.mem_filter.mp hi).2)
  rw [he]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
