/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Forced

/-! # Multiplicity of ordered placements for each colored ring -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


open Fin.CommRing
variable {n : ℕ} [NeZero n] {k : Counts}

/-- Counts of marked sites distinguished by the signed jump before orientation. -/
def markedCounts (x : Fin n → Fin 3) : Counts :=
  let c := fun a => (Finset.univ.filter fun j => marked x j ∧ jump x j = a).card
  (c 1,c (-1),c 0)

theorem placement_ranges (u : Mark k → Fin n) (x : Fin n → Fin 3)
    (he : ∀ j, marked x j ↔ ∃ i, u i = j) (hj : ∀ i, jump x (u i) = label k i) :
    Set.range (fun i : Fin k.1 => u (.inl i)) = {j | marked x j ∧ jump x j = 1} ∧
    Set.range (fun i : Fin k.2.1 => u (.inr (.inl i))) = {j | marked x j ∧ jump x j = -1} ∧
    Set.range (fun i : Fin k.2.2 => u (.inr (.inr i))) = {j | marked x j ∧ jump x j = 0} := by
  refine ⟨?_,?_,?_⟩ <;> ext j <;> constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(he _).mpr ⟨_,rfl⟩,hj _⟩
  · rintro ⟨h,h'⟩
    obtain ⟨i|i|i,rfl⟩ := (he j).mp h
    · exact ⟨i,rfl⟩
    all_goals simp [hj,label] at h'
  · rintro ⟨i,rfl⟩
    exact ⟨(he _).mpr ⟨_,rfl⟩,hj _⟩
  · rintro ⟨h,h'⟩
    obtain ⟨i|i|i,rfl⟩ := (he j).mp h
    · simp [hj,label] at h'
    · exact ⟨i,rfl⟩
    simp [hj,label] at h'
  · rintro ⟨i,rfl⟩
    exact ⟨(he _).mpr ⟨_,rfl⟩,hj _⟩
  · rintro ⟨h,h'⟩
    obtain ⟨i|i|i,rfl⟩ := (he j).mp h
    · simp [hj,label] at h'
    · simp [hj,label] at h'
    exact ⟨i,rfl⟩

theorem placement_counts (u : Mark k → Fin n) (hu : Function.Injective u) (x : Fin n → Fin 3)
    (he : ∀ j, marked x j ↔ ∃ i, u i = j) (hj : ∀ i, jump x (u i) = label k i) :
    markedCounts x = k := by
  have hc {m : ℕ} {a : ℤ} {v : Fin m → Fin n} (hv : Function.Injective v)
      (hr : Set.range v = {j | marked x j ∧ jump x j = a}) :
      (Finset.univ.filter fun j => marked x j ∧ jump x j = a).card = m := by
    have eq : (Finset.univ.filter fun j => marked x j ∧ jump x j = a) =
        Finset.univ.image v := by
      ext j
      simpa using (Set.ext_iff.mp hr j).symm
    rw [eq,Finset.card_image_of_injective _ hv,Finset.card_univ,Fintype.card_fin]
  obtain ⟨h₁,h₂,h₃⟩ := placement_ranges u x he hj
  exact Prod.ext (hc (hu.comp Sum.inl_injective) h₁) (Prod.ext
    (hc (hu.comp (Sum.inr_injective.comp Sum.inl_injective)) h₂)
    (hc (hu.comp (Sum.inr_injective.comp Sum.inr_injective)) h₃))

omit [NeZero n] in
theorem reorder_range {m : ℕ} {u v : Fin m → Fin n} (hu : Function.Injective u)
    (_hv : Function.Injective v) (hr : Set.range u = Set.range v) :
    ∃ e : Equiv.Perm (Fin m), ∀ i, u i = v (e i) := by
  have h (i) : ∃ j, v j = u i := (Set.ext_iff.mp hr (u i)).mp (Set.mem_range_self i)
  choose f hf using h
  have hi : Function.Injective f := fun i j h =>
    hu ((hf i).symm.trans ((congrArg v h).trans (hf j)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),fun i => (hf i).symm⟩

theorem placement_multiplicity (x : Fin n → Fin 3) (T : Finset (Mark k → Fin n))
    (hi : ∀ u ∈ T, Function.Injective u)
    (h : ∀ u ∈ T, (∀ j, marked x j ↔ ∃ i, u i = j) ∧ ∀ i, jump x (u i) = label k i) :
    T.card ≤ k.1.factorial * (k.2.1.factorial * k.2.2.factorial) := by
  rcases T.eq_empty_or_nonempty with rfl|⟨v,hv⟩
  · simp
  have hr (u : T) := placement_ranges u.val x (h _ u.property).1 (h _ u.property).2
  obtain ⟨h₁,h₂,h₃⟩ := hr ⟨v,hv⟩
  have hI (u : T) := hi _ u.property
  have hV := hi v hv
  choose a ha using fun u : T => reorder_range ((hI u).comp Sum.inl_injective)
    (hV.comp Sum.inl_injective) ((hr u).1.trans h₁.symm)
  choose b hb using fun u : T => reorder_range
    ((hI u).comp (Sum.inr_injective.comp Sum.inl_injective))
    (hV.comp (Sum.inr_injective.comp Sum.inl_injective)) ((hr u).2.1.trans h₂.symm)
  choose c hc using fun u : T => reorder_range
    ((hI u).comp (Sum.inr_injective.comp Sum.inr_injective))
    (hV.comp (Sum.inr_injective.comp Sum.inr_injective)) ((hr u).2.2.trans h₃.symm)
  have inj : Function.Injective (fun u : T => (a u,b u,c u)) := by
    intro u w e
    simp only [Prod.mk.injEq] at e
    apply Subtype.ext
    funext i
    rcases i with i|i|i
    · exact (ha u i).trans (by rw [e.1]; exact (ha w i).symm)
    · exact (hb u i).trans (by rw [e.2.1]; exact (hb w i).symm)
    exact (hc u i).trans (by rw [e.2.2]; exact (hc w i).symm)
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_perm,Fintype.card_fin]
    using Fintype.card_le_of_injective _ inj

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
