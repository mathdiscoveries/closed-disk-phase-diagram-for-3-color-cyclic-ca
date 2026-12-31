/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Windows

/-! # Forcing separated three-site patterns and excluding additional marks -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


open Fin.CommRing
variable {n : ℕ} [NeZero n] {k : Counts} {u : Mark k → Fin n}

/-- The prescribed neighborhood at a positive step, a negative step or a spike. -/
def preset (k : Counts) : Mark k → Fin 3 → Fin 3 :=
  Sum.elim (fun _ => ![1,2,0]) (Sum.elim (fun _ => ![0,2,1]) (fun _ => ![1,2,1]))

theorem forced_mass (p : ColorProbTriple)
    (hu : Function.Injective (Function.uncurry (window ∘ u))) :
    (iidColors n p).toMeasure.real {x | ∀ i, x ∘ window (u i) = preset k i} =
      (p.val 0 * p.val 1 * p.val 2)^(k.1+k.2.1) * ((p.val 1)^2 * p.val 2)^k.2.2 := by
  let e := (Fintype.equivFin (Mark k)).symm
  have h : Function.Injective (Function.uncurry (fun i => window (u (e i)))) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    exact Prod.ext (e.injective (congrArg Prod.fst (hu (a₁ := (e i,a)) (a₂ := (e j,b)) he)))
      (congrArg (@Prod.snd (Mark k) (Fin 3)) (hu (a₁ := (e i,a)) (a₂ := (e j,b)) he))
  have he := block_mass p _ h (fun i => {preset k (e i)})
  have he' : {x : Fin n → Fin 3 | ∀ i, x ∘ window (u i) = preset k i} =
      {x | ∀ i, x ∘ window (u (e i)) ∈ ({preset k (e i)} : Set (Fin 3 → Fin 3))} := by
    ext x
    exact ⟨fun h i => h (e i),fun h i => by obtain ⟨j,rfl⟩ := e.surjective i; exact h j⟩
  rw [he',he,Equiv.prod_comp e (fun i => (iidColors 3 p).toMeasure.real {preset k i})]
  simp only [Fintype.prod_sum_type,preset,Sum.elim_inl,Sum.elim_inr,triple_mass,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_add]
  ring

theorem no_extra (x y : Fin n → Fin 3) (hx : ∀ i, x ∘ window (u i) = preset k i)
    (hy : ∀ j, ¬ marked y j)
    (hd : ∀ i, y (u i-1-1) ≠ 2 ∧ y (u i+1+1) ≠ 2)
    (he : Set.EqOn y x (Set.range (Function.uncurry (window ∘ u)))ᶜ) :
    (∀ j, marked x j ↔ ∃ i, u i = j) ∧ ∀ i, jump x (u i) = label k i := by
  have h (i : Mark k) : marked x (u i) ∧ jump x (u i) = label k i ∧
      x (u i - 1) ≠ 2 ∧ x (u i+1) ≠ 2 := by
    have hl : x (u i - 1) = preset k i 0 := congrFun (hx i) 0
    have hc : x (u i) = preset k i 1 := congrFun (hx i) 1
    have hr : x (u i + 1) = preset k i 2 := congrFun (hx i) 2
    rw [marked,jump,hl,hc,hr]
    rcases i with i | i | i <;> simp [preset,label]
  refine ⟨fun j => ⟨fun hj => ?_,?_⟩,fun i => (h i).2.1⟩
  · by_contra hn
    have hj' : j ∉ Set.range (Function.uncurry (window ∘ u)) := by
      rintro ⟨⟨i,b⟩,hb⟩
      fin_cases b
      · exact (h i).2.2.1 ((congrArg x hb).trans hj.1)
      · exact hn ⟨i,hb⟩
      · exact (h i).2.2.2 ((congrArg x hb).trans hj.1)
    have hj2 := (he hj').trans hj.1
    have hl : j-1 ∉ Set.range (Function.uncurry (window ∘ u)) := by
      rintro ⟨⟨i,b⟩,hb⟩
      fin_cases b
      · change u i - 1 = j - 1 at hb
        exact hn ⟨i,sub_left_injective hb⟩
      · exact (h i).2.2.2 (by rw [show u i = j-1 from hb,sub_add_cancel]; exact hj.1)
      · exact (hd i).2 (by rw [show u i+1 = j-1 from hb,sub_add_cancel]; exact hj2)
    have hr : j+1 ∉ Set.range (Function.uncurry (window ∘ u)) := by
      rintro ⟨⟨i,b⟩,hb⟩
      fin_cases b
      · exact (hd i).1 (by rw [show u i-1 = j+1 from hb,add_sub_cancel_right]; exact hj2)
      · exact (h i).2.2.1 (by rw [show u i = j+1 from hb,add_sub_cancel_right]; exact hj.1)
      · exact hn ⟨i,add_right_cancel (show u i + 1 = j + 1 from hb)⟩
    apply hy j
    exact ⟨hj2,by rw [he hl,he hr]; exact hj.2⟩
  · rintro ⟨i,rfl⟩
    exact (h i).1

omit [NeZero n] in
theorem single_two (p : ColorProbTriple) (j : Fin n) :
    (iidColors n p).toMeasure.real {x | x j = 2} = p.val 2 := by
  let ν := (PMF.ofFintype (fun i => ENNReal.ofReal (p.val i)) (color_sum p)).toMeasure
  rw [measureReal_def]
  change ((Measure.pi (fun _ : Fin n => ν)) ((fun x => x j) ⁻¹' {2})).toReal = _
  rw [← Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _),
    (measurePreserving_eval (fun _ : Fin n => ν) j).map_eq]
  simp [ν,ENNReal.toReal_ofReal (p.property.1 _)]

theorem placement_lower (p : ColorProbTriple)
    (hu : Function.Injective (Function.uncurry (window ∘ u))) :
    ((p.val 0 * p.val 1 * p.val 2)^(k.1+k.2.1) * ((p.val 1)^2 * p.val 2)^k.2.2) *
      ((iidColors n p).toMeasure.real {x | ∀ i, ¬ marked x i} -
        Fintype.card (Mark k) * (p.val 2 + p.val 2)) ≤
    (iidColors n p).toMeasure.real {x | (∀ j, marked x j ↔ ∃ i, u i = j) ∧
      ∀ i, jump x (u i) = label k i} := by
  let μ := (iidColors n p).toMeasure
  let s := Set.range (Function.uncurry (window ∘ u))
  let A := {x : Fin n → Fin 3 | ∀ i, x ∘ window (u i) = preset k i}
  let B := {x : Fin n → Fin 3 | ∃ y, (∀ j, ¬ marked y j) ∧
    (∀ i, y (u i-1-1) ≠ 2 ∧ y (u i+1+1) ≠ 2) ∧ Set.EqOn y x sᶜ}
  let D (i : Mark k) := {x : Fin n → Fin 3 | x (u i-1-1) = 2} ∪ {x | x (u i+1+1) = 2}
  have hD : μ.real (⋃ i, D i) ≤ Fintype.card (Mark k) * (p.val 2 + p.val 2) := by
    refine (measureReal_iUnion_fintype_le D).trans ((Finset.sum_le_sum
      (g := fun _ => p.val 2 + p.val 2) (fun i _ => ?_)).trans (by simp [mul_add]))
    exact (measureReal_union_le _ _).trans (add_le_add (single_two p _).le (single_two p _).le)
  have hB : μ.real {x | ∀ j, ¬ marked x j} ≤ μ.real B + μ.real (⋃ i, D i) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro x hx
    by_cases h : x ∈ ⋃ i, D i
    · exact Or.inr h
    exact Or.inl ⟨x,hx,fun i => ⟨fun he => h (Set.mem_iUnion.mpr ⟨i,Or.inl he⟩),
      fun he => h (Set.mem_iUnion.mpr ⟨i,Or.inr he⟩)⟩,fun _ _ => rfl⟩
  have hind : μ.real (A ∩ B) = μ.real A * μ.real B := by
    apply iid_disjoint p s
    · intro x y he hx i
      exact (funext fun j => (he (show window (u i) j ∈ s from ⟨(i,j),rfl⟩)).symm).trans (hx i)
    rintro x y he ⟨z,hz,hd,he'⟩
    exact ⟨z,hz,hd,he'.trans he⟩
  rw [← forced_mass p hu]
  refine le_trans (b := μ.real (A ∩ B)) ?_ (measureReal_mono ?_)
  · rw [hind]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr
      (hB.trans (add_le_add le_rfl hD))) measureReal_nonneg
  rintro x ⟨hx,y,hy,hd,he⟩
  exact no_extra x y hx hy hd he


end ClosedDiskPhaseDiagramRandomThreeColorCyclic
