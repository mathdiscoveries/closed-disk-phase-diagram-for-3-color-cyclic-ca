/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.LocalMarks
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Records

/-! # A record after a negative mark or spike forces a stopping mark -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n] {x : Fin n → Fin 3}

theorem climb {a : ℤ} {P : (b : ℤ) → a ≤ b → Prop}
    (base : P a le_rfl) (succ : ∀ i hi, P i hi → P (i+1) (by omega))
    (b : ℤ) (h : a ≤ b) : P b h := by
  suffices ∀ m : ℕ, P (a+m) (by omega) by
    have hh := this (b-a).toNat
    simpa [Int.toNat_of_nonneg (sub_nonneg.mpr h)] using hh
  intro m
  induction m with
  | zero => simpa using base
  | succ m ih => simpa [add_assoc] using succ _ _ ih

theorem base_mono {a b : ℤ} (hab : a ≤ b)
    (h : ∀ j : ℤ, a ≤ j → j < b → jump (oriented x) j ≠ -1) :
    baseHeight x a ≤ baseHeight x b := by
  induction b, hab using climb with
  | base => exact le_rfl
  | succ i hi ih =>
    have h' := ih (fun j hj hk => h j hj (by omega))
    have hj := h i hi (by omega)
    have ht := (offset_bounds (oriented x) i).2.2.2.2.2.2.1
    rw [base_step]
    omega

theorem base_first {a b : ℤ} (hab : a ≤ b)
    (hu : baseHeight x a < baseHeight x b) :
    ∃ j : ℤ, a ≤ j ∧ j < b ∧ baseHeight x j = baseHeight x a ∧
      jump (oriented x) j = 1 := by
  obtain ⟨j,⟨hj,hv⟩,hl⟩ := Int.exists_least_of_bdd
    (P := fun j => a ≤ j ∧ baseHeight x a < baseHeight x j)
    ⟨a,fun _ h => h.1⟩ ⟨b,hab,hu⟩
  have hlt : a < j := hj.lt_of_ne (fun he => hv.ne (congrArg _ he))
  have hle := hl b ⟨hab,hu⟩
  have hm : baseHeight x (j-1) ≤ baseHeight x a :=
    le_of_not_gt fun hh => by have := hl (j-1) ⟨by omega,hh⟩; omega
  have hd : 3 ∣ baseHeight x (j-1) - baseHeight x a := by
    suffices ∀ i : ℤ, a ≤ i → 3 ∣ baseHeight x i - baseHeight x a from this _ (by omega)
    intro i hi
    induction i,hi using climb with
    | base => simp
    | succ i hi ih => rw [base_step]; omega
  have he := base_step x (j-1)
  rw [sub_add_cancel] at he
  have hs := (offset_bounds (oriented x) ((j-1:ℤ):Fin n)).2.2.2.2.2.2.2
  exact ⟨j-1,by omega,by omega,by omega,by omega⟩

/-- Stop at a positive jump, or at a spike if the start was a spike.
The extra height hypothesis handles the negative case at the left endpoint. -/
theorem base_cross (i : ℤ) (hi : marked (oriented x) i) (hj : jump (oriented x) i ≠ 1)
    (hl : jump (oriented x) i = -1 → ∃ u ≤ i, baseHeight x i ≤ height x u) :
    ∃ j : ℤ, i < j ∧ j ≤ i + (sSup (recordGaps (height x)) : ℕ) ∧
      marked (oriented x) j ∧ baseHeight x j = baseHeight x (i+1) ∧
      (jump (oriented x) j = 1 ∨ jump (oriented x) i = 0 ∧ jump (oriented x) j = 0) := by
  have hn := NeZero.pos n
  have hp := height_period x
  have hw := abs_nonneg (winding x)
  obtain ⟨a,b,ha,hb,_,hbr,_,_,hg⟩ := around hn hw hp i
  have hmax := (gap_max hn hw hp).1.2 hg
  have hstep := base_step x i
  obtain ⟨_,_,_,hi',_,_,hs,hs'⟩ := offset_bounds (oriented x) i
  obtain ⟨_,ho,_,hb',hm,_,_,hv⟩ := offset_bounds (oriented x) b
  have he : height x b = baseHeight x b + offset (oriented x) b := by simp [baseHeight]
  by_cases hu : baseHeight x (i+1) < baseHeight x b
  · obtain ⟨j,hj₁,hj₂,hj₃,hj₄⟩ := base_first (by omega) hu
    exact ⟨j,by omega,by omega,(offset_bounds (oriented x) j).2.2.2.2.1
      (by omega),hj₃,Or.inl hj₄⟩
  have hzero : jump (oriented x) i = 0 := by
    by_contra h
    have hneg : jump (oriented x) i = -1 := by clear hl; omega
    obtain ⟨u,hu',hh⟩ := hl hneg
    clear hl
    have := hbr u (by omega)
    omega
  have ht := hi'.mpr ⟨hi,hzero.ge⟩
  have hei : height x i = baseHeight x i + offset (oriented x) i := by simp [baseHeight]
  have := hbr i hb.le
  obtain ⟨hbm,hbs⟩ := hb'.mp (by omega)
  exact ⟨b,hb,by omega,hbm,by omega,by omega⟩

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
