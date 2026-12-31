/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.FullTurn
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SurvivalLaw

/-! # Removing the candidate spike and counting admissible orders -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem omit_sum {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M] (p : ι) (f : ι → M) :
    (∑ j : {i // i ≠ p}, f j.val) + f p = ∑ j, f j := by
  rw [← Finset.sum_subtype (Finset.univ.erase p) (by simp : ∀ x, x ∈ Finset.univ.erase p ↔ x ≠ p)]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ _)

variable {a c : ℕ}
local notation "K" => ((a,a,c+1) : Counts)

theorem pivot_total (p : Mark K) (hp : sign K p = 0) :
    ∑ j : {i // i ≠ p}, sign K j.val = 0 := by
  have h := omit_sum p (sign K)
  rw [hp,add_zero] at h
  rw [h]
  simp [sign,Fintype.sum_sum_type]

theorem pivot_weight (p : Mark K) (hp : sign K p = 0) :
    wordWeight (fun j : {i // i ≠ p} => sign K j.val) Finset.univ =
      bridgeFactor (a+c) a 0 := by
  have hu := omit_sum p (fun i => if sign K i ≠ -1 then (1:ℝ) else 0)
  have hb := omit_sum p (fun i => if sign K i = -1 then (1:ℝ) else 0)
  rw [hp,ite_eq_left (by norm_num)] at hu
  rw [hp,ite_eq_right (by norm_num),add_zero] at hb
  simp only [Fintype.sum_sum_type] at hu hb
  unfold wordWeight
  rw [pivot_total p hp,Int.cast_zero,← Finset.sum_boole,← Finset.sum_boole]
  congr 1
  · refine add_right_cancel (b := (1:ℝ)) ?_
    exact hu.trans (by simp [sign,add_assoc])
  · exact hb.trans (by simp [sign])

theorem pivot_survives (p : Mark K) (hp : sign K p = 0) (x : Mark K → ℝ) :
    (∀ j, j ≠ p → sign K j = -1 ∨ balance K x p j < 0) ↔
      survives (fun j : {i // i ≠ p} => sign K j.val) Finset.univ
        (fun j => arc K x p j.val) := by
  have he (j : Mark K) :
      balance K x p j + (∑ i : {i // i ≠ p}, if arc K x p j ≤ arc K x p i.val
        then sign K i.val else 0) = 0 := by
    have h := omit_sum p (fun i => if arc K x p i < arc K x p j then sign K i else 0)
    rw [hp,ite_self,add_zero] at h
    rw [balance,← h,← Finset.sum_add_distrib]
    refine Eq.trans ?_ (pivot_total p hp)
    apply Finset.sum_congr rfl
    intro i _
    by_cases hl : arc K x p i.val < arc K x p j
    · rw [ite_eq_left hl,ite_eq_right (not_le.mpr hl),add_zero]
    rw [ite_eq_right hl,ite_eq_left (not_lt.mp hl),zero_add]
  unfold survives
  dsimp only
  constructor
  · intro h j _
    exact (h j.val j.property).imp_right (fun hj => by have := he j.val; omega)
  · intro h j hj
    exact (h ⟨j,hj⟩ (Finset.mem_univ _)).imp_right (fun hs => by
      have := he j
      dsimp only at hs
      omega)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
