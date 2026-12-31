/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.LocalMarks
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Binary

/-! # Reading labeled positions in the direction of nonnegative winding -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing

/-- Label before orienting a sample by the two signed counts. -/
def label (k : Counts) : Mark k → ℤ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => -1) (fun _ => 0))

/-- Site in the reflected ring when negative marks are more numerous. -/
def reading {n : ℕ} [NeZero n] (k : Counts) (u : Mark k → Fin n) (i : Mark k) :=
  if k.1 < k.2.1 then -u i else u i

variable {n : ℕ} [NeZero n] {x : Fin n → Fin 3} {k : Counts}
  {u : Mark k → Fin n}

theorem label_winding (hu : Function.Injective u)
    (he : ∀ j, marked x j ↔ ∃ l, u l = j)
    (hj : ∀ l, jump x (u l) = label k l) :
    winding x = 3 * ((k.1:ℤ) - k.2.1) := by
  rw [jump_sum]
  have heq : ∑ j, jump x j = ∑ i, jump x (u i) := by
    rw [← Finset.sum_image hu.injOn]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ h
    by_contra h'
    obtain ⟨l,hl⟩ := (he j).mp ((offset_bounds x j).2.2.2.2.1 h')
    exact h (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,hl⟩)
  simp_rw [heq,hj]
  simp [label,Fintype.sum_sum_type,sub_eq_add_neg]

theorem label_order (hu : Function.Injective u)
    (he : ∀ j, marked x j ↔ ∃ l, u l = j)
    (hj : ∀ l, jump x (u l) = label k l) :
    Function.Injective (reading k u) ∧
    (∀ j, marked (oriented x) j ↔ ∃ l, reading k u l = j) ∧
    ∀ l, jump (oriented x) (reading k u l) = sign k l := by
  have hw := label_winding hu he hj
  have ht : winding x < 0 ↔ k.1 < k.2.1 := by omega
  by_cases h : k.1 < k.2.1
  · simp only [Function.Injective,oriented,ht,reading,sign,h,ite_true]
    refine ⟨fun _ _ h => hu (neg_injective h),?_,?_⟩
    · intro j
      rw [(jump_reverse x j).2,he]
      exact exists_congr fun _ => by rw [neg_eq_iff_eq_neg]
    intro l
    rw [(jump_reverse x _).1,neg_neg,hj]
    rfl
  simp only [Function.Injective,oriented,ht,reading,sign,ite_eq_right h]
  exact ⟨hu,he,hj⟩

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
