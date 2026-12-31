/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BlockMass
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.LocalMarks

/-! # Avoidance of locally dependent marks on a ring -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

theorem iid_disjoint {n : ℕ} (p : ColorProbTriple) (s : Set (Fin n))
    {A B : Set (Fin n → Fin 3)}
    (ha : ∀ x y, Set.EqOn x y s → x ∈ A → y ∈ A)
    (hb : ∀ x y, Set.EqOn x y sᶜ → x ∈ B → y ∈ B) :
    (iidColors n p).toMeasure.real (A ∩ B) =
      (iidColors n p).toMeasure.real A * (iidColors n p).toMeasure.real B := by
  let ν := (PMF.ofFintype (fun j => ENNReal.ofReal (p.val j)) (color_sum p)).toMeasure
  have hi : iIndepFun (fun k : Fin n => fun x : Fin n → Fin 3 => x k)
      (iidColors n p).toMeasure :=
    iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ => id)
      (fun _ => measurable_id.aemeasurable)
  let R (t : Set (Fin n)) (x : Fin n → Fin 3) := fun i : t => x i
  have eq (t : Set (Fin n)) (E : Set (Fin n → Fin 3))
      (h : ∀ x y, Set.EqOn x y t → x ∈ E → y ∈ E) : R t ⁻¹' (R t '' E) = E := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro y ⟨x,hx,he⟩
    exact h x y (fun i hi => congrFun he ⟨i,hi⟩) hx
  have h := (hi.indepFun_set s sᶜ disjoint_compl_right (fun _ => measurable_of_finite _)
    ).measure_inter_preimage_eq_mul (R s '' A) (R sᶜ '' B)
      (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
  change (iidColors n p).toMeasure (R s ⁻¹' _ ∩ R sᶜ ⁻¹' _) = (iidColors n p).toMeasure (R s ⁻¹' _) * (iidColors n p).toMeasure (R sᶜ ⁻¹' _) at h
  rw [eq s A ha,eq sᶜ B hb] at h
  simp only [measureReal_def,h,ENNReal.toReal_mul]

open Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- The conditional avoidance estimate used to place finitely many marked triples.
Only four other centers can share sites with a given triple. -/
theorem avoid_ratio (p : ColorProbTriple) (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i : Fin n, (iidColors n p).toMeasure.real {x | marked x i} ≤ q*(1-q)^4)
    (S T : Finset (Fin n)) (ht : T ⊆ S) :
    (1-q)^(S.card-T.card) * (iidColors n p).toMeasure.real {x | ∀ j ∈ T, ¬ marked x j} ≤
      (iidColors n p).toMeasure.real {x | ∀ j ∈ S, ¬ marked x j} := by
  let μ := (iidColors n p).toMeasure
  let A (U : Finset (Fin n)) := {x : Fin n → Fin 3 | ∀ j ∈ U, ¬ marked x j}
  change _ * μ.real (A T) ≤ μ.real (A S)
  have hq' := sub_nonneg.mpr hq.2
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    by_cases h : S ⊆ T
    · simp [Finset.Subset.antisymm h ht]
    obtain ⟨i,hi,hit⟩ := Finset.not_subset.mp h
    let U := S.erase i
    let N : Finset (Fin n) := {i-1,i+1,i-1-1,i+1+1}
    let V := U \ N
    have hu : U ⊂ S := Finset.erase_ssubset hi
    have hv : V ⊆ U := Finset.sdiff_subset
    have ht' : T ⊆ U := Finset.subset_erase.mpr ⟨ht,hit⟩
    have hc : S.card-T.card = U.card-T.card+1 := by
      have := Finset.card_le_card ht'
      have he : U.card = S.card-1 := Finset.card_erase_of_mem hi
      have := Finset.card_pos.mpr ⟨i,hi⟩
      omega
    have hd : U.card - V.card ≤ 4 := by
      have : N.card ≤ 4 := by
        unfold N
        exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ
          ((Finset.card_insert_le ..).trans (Nat.succ_le_succ
            ((Finset.card_insert_le ..).trans (by simp)))))
      have := Finset.le_card_sdiff N U
      unfold V
      omega
    have hv' : (1-q)^4 * μ.real (A V) ≤ μ.real (A U) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq' (sub_le_self _ hq.1) hd)
        measureReal_nonneg).trans (ih U hu V hv)
    let E := {x : Fin n → Fin 3 | marked x i}
    have hind : μ.real (E ∩ A V) = μ.real E * μ.real (A V) := by
      apply iid_disjoint p {i,i-1,i+1}
      · intro x y he hx
        unfold E at *
        simp only [Set.mem_ofPred_eq,marked] at hx ⊢
        rwa [← he (show i ∈ ({i,i-1,i+1} : Set (Fin n)) by simp),
          ← he (show i-1 ∈ ({i,i-1,i+1} : Set (Fin n)) by simp),
          ← he (show i+1 ∈ ({i,i-1,i+1} : Set (Fin n)) by simp)]
      intro x y he hx j hj
      have hj' := Finset.mem_sdiff.mp hj
      have hji := (Finset.mem_erase.mp hj'.1).1
      have hN := hj'.2
      simp only [N,Finset.mem_insert,Finset.mem_singleton,not_or] at hN
      have h₀ : j ∉ ({i,i-1,i+1} : Set (Fin n)) := by simp [hji,hN.1,hN.2.1]
      have hl : j-1 ∉ ({i,i-1,i+1} : Set (Fin n)) := by
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff,sub_eq_iff_eq_add,sub_add_cancel]
        exact fun h => h.elim hN.2.1 (fun h => h.elim hji hN.2.2.2)
      have hr' : j+1 ∉ ({i,i-1,i+1} : Set (Fin n)) := by
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff,eq_sub_iff_add_eq.symm,add_sub_cancel_right]
        exact fun h => h.elim hN.1 (fun h => h.elim hN.2.2.1 hji)
      unfold marked
      rw [← he h₀,← he hl,← he hr']
      exact hx j hj
    have hsub : A U ⊆ A S ∪ (E ∩ A V) := by
      intro x hx
      by_cases hxi : marked x i
      · exact Or.inr ⟨hxi,fun j hj => hx j (hv hj)⟩
      left
      intro j hj
      by_cases he : j = i
      · exact he.symm ▸ hxi
      exact hx j (Finset.mem_erase.mpr ⟨he,hj⟩)
    have hle := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
    rw [hind] at hle
    have he : μ.real E * μ.real (A V) ≤ q * μ.real (A U) := by
      refine (mul_le_mul_of_nonneg_right (hr i) measureReal_nonneg).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hv' hq.1
    rw [hc,pow_succ',mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih U hu T ht') hq').trans ?_
    linarith


end ClosedDiskPhaseDiagramRandomThreeColorCyclic
