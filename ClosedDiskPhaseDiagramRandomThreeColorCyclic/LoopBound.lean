/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.CircuitBound

/-! # Descending loops and a median for their peak heights -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing

/-- A block with a common endpoint color and net descent. -/
def downLoop {n : ℕ} [NeZero n] (a : Fin 3) (x : Fin n → Fin 3) : Prop :=
  x 0 = a ∧ x (-1) = a ∧ winding x < 0

theorem descent_mass {k : ℕ} (p : ColorProbTriple) (a : Fin 3) {d : ℝ}
    (hd : d ≤ k * (p.val a * (p.val 0 * p.val 1 * p.val 2))) :
    p.val a ^ 8 * (1 - Real.exp (-d)) ≤
      4 * (iidColors (4*(k+2)) p).toMeasure.real {x | downLoop a x} := by
  let n := 4*(k+2)
  let μ := (iidColors n p).toMeasure
  let e : Equiv.Perm (Fin n) := Equiv.neg _
  let A := {x : Fin n → Fin 3 | downLoop a x}
  have he : {x : Fin n → Fin 3 | frame a x ∧ winding x ≠ 0} ⊆ A ∪ {x | x ∘ e ∈ A} := by
    rintro x ⟨⟨h₁,h₂⟩,hw⟩
    have h0 : x 0 = a := congrFun h₁ 0
    have h1 : x 1 = a := congrFun h₁ 1
    rcases lt_or_gt_of_ne hw with h|h
    · have hl : quad (Fin.last (k+1)) 3 = -1 := by
        apply eq_neg_iff_add_eq_zero.mpr
        have hc : (((4*(k+1)+3:ℕ)) : Fin n) = quad (Fin.last (k+1)) 3 := by
          apply Fin.ext
          rw [Fin.val_natCast,Nat.mod_eq_of_lt (by unfold n; omega)]
          rfl
        rw [← hc,← Nat.cast_add_one,show 4*(k+1)+3+1 = n by unfold n; omega,Fin.natCast_self]
      exact Or.inl ⟨h0,hl ▸ congrFun h₂ 3,h⟩
    right
    change downLoop a (fun i => x (-i))
    refine ⟨by dsimp only; rw [neg_zero]; exact h0,by dsimp only; rw [neg_neg]; exact h1,?_⟩
    rw [reverse_sum]; exact neg_neg_of_pos h
  have ht : μ.real {x | frame a x ∧ winding x ≠ 0} ≤ μ.real A + μ.real A :=
    (measureReal_mono he).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (iid_perm p e A).le))
  refine (circuit_bound a p hd).trans ?_
  change 2 * μ.real _ ≤ 4 * μ.real A
  linarith

theorem finite_median {α : Type} [Fintype α] [Nonempty α] [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A : Set α) (f : α → ℤ) :
    ∃ v : ℤ, μ.real A / 2 ≤ μ.real {x | x ∈ A ∧ f x ≤ v} ∧
      μ.real A / 2 ≤ μ.real {x | x ∈ A ∧ v ≤ f x} := by
  let P := fun y => μ.real A / 2 ≤ μ.real {x | x ∈ A ∧ f x ≤ f y}
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have h : P y := by
    have he : {x | x ∈ A ∧ f x ≤ f y} = A := Set.ext fun x =>
      ⟨And.left,fun hx => ⟨hx,hy x (Finset.mem_univ _)⟩⟩
    unfold P
    rw [he]
    exact half_le_self measureReal_nonneg
  obtain ⟨z,hz,hm⟩ := Finset.exists_min_image (Finset.univ.filter P) f
    ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  refine ⟨f z,(Finset.mem_filter.mp hz).2,?_⟩
  let L := {x | x ∈ A ∧ f x < f z}
  have hl : μ.real L ≤ μ.real A / 2 := by
    by_cases hem : L.Nonempty
    · obtain ⟨u,hu,hu'⟩ := Finset.exists_max_image L.toFinset f (Set.toFinset_nonempty.mpr hem)
      have hh : ¬ P u := fun hp => (Set.mem_toFinset.mp hu).2.not_ge
        (hm u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))
      exact le_trans (measureReal_mono (μ := μ) (s₁ := L) (s₂ := {x | x ∈ A ∧ f x ≤ f u}) fun x hx => ⟨hx.1,hu' x (Set.mem_toFinset.mpr hx)⟩)
        (le_of_not_ge hh)
    rw [Set.not_nonempty_iff_eq_empty.mp hem,measureReal_empty]
    positivity
  have hu : A ⊆ L ∪ {x | x ∈ A ∧ f z ≤ f x} :=
    fun x hx => (lt_or_ge (f x) (f z)).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
  linarith [(measureReal_mono (μ := μ) hu).trans (measureReal_union_le _ _)]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
