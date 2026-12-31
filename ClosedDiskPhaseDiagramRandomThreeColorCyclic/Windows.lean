/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Avoidance
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.MarkOrder

/-! # Three-site probabilities and an explicit lower bound on the void probability -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- The three sites inspected by a mark at i, in left-to-right order. -/
def window (i : Fin n) : Fin 3 → Fin n := ![i-1,i,i+1]

theorem window_inj (hn : 3 ≤ n) (i : Fin n) : Function.Injective (window i) := by
  have h : (0:Fin n) ≠ 1 := by
    intro he
    have := congrArg Fin.val he
    rw [Fin.val_zero,Fin.val_one',Nat.mod_eq_of_lt (by omega)] at this
    omega
  have h' : (0:Fin n) ≠ 1+1 := by
    rw [← Nat.cast_one (R := Fin n),← Nat.cast_add]
    intro he
    have := congrArg Fin.val he
    simp only [Fin.val_zero,Fin.val_natCast,Nat.mod_eq_of_lt (show 1+1 < n by omega)] at this
    omega
  have hl : i-1 ≠ i := fun he => h (add_left_cancel ((add_zero i).trans
    ((sub_add_cancel i 1).symm.trans (congrArg (· + 1) he))))
  have hr : i ≠ i+1 := fun he => h (add_left_cancel ((add_zero i).trans he))
  have hlr : i-1 ≠ i+1 := by
    intro he
    exact h' (add_left_cancel (a := i) (by rw [add_zero,← add_assoc,← he,sub_add_cancel]))
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [window,hl,hr,hlr,hl.symm,hr.symm,hlr.symm]

theorem triple_mass (p : ColorProbTriple) (a b c : Fin 3) :
    (iidColors 3 p).toMeasure.real {![a,b,c]} = p.val a * p.val b * p.val c := by
  rw [measureReal_def]
  change (Measure.pi _ {![a,b,c]}).toReal = _
  rw [Measure.pi_singleton,ENNReal.toReal_prod]
  simp [Fin.prod_univ_three,ENNReal.toReal_ofReal (p.property.1 _),mul_assoc]

theorem marked_mass (p : ColorProbTriple) (hn : 3 ≤ n) (i : Fin n) :
    (iidColors n p).toMeasure.real {x | marked x i} =
      2 * (p.val 0 * p.val 1 * p.val 2) + (p.val 1)^2 * p.val 2 +
      2 * p.val 1 * (p.val 2)^2 := by
  let A := {x : Fin n → Fin 3 | x (i-1) = 1 ∧ x i = 2}
  let B := {x : Fin n → Fin 3 | x i = 2 ∧ x (i+1) = 1}
  let μ := (iidColors n p).toMeasure
  have he : A ∪ B = {x | marked x i} := by
    ext x
    simp only [A,B,Set.mem_union,Set.mem_ofPred_eq,marked]
    tauto
  have ht : μ.real (A ∩ B) = p.val 1 * p.val 2 * p.val 1 := by
    have ee : A ∩ B = (fun x : Fin n → Fin 3 => x ∘ window i) ⁻¹' {![1,2,1]} := by
      ext x
      simp [A,B,funext_iff,Fin.forall_fin_succ,window,and_assoc]
    rw [ee,← triple_mass,measureReal_def,← Measure.map_apply (measurable_of_finite _)
      (measurableSet_singleton _)]
    exact congrArg (fun ν : Measure (Fin 3 → Fin 3) => (ν {![1,2,1]}).toReal)
      (iid_slice p _ (window_inj hn i))
  have hm := measureReal_union_add_inter (μ := μ) (s := A) (Set.toFinite B).measurableSet
  have hh := window_inj hn i
  have ha : i-1 ≠ i := hh.ne (show (0:Fin 3) ≠ 1 by decide)
  have hb : i ≠ i+1 := hh.ne (show (1:Fin 3) ≠ 2 by decide)
  rw [he,ht,show μ.real A = p.val 1 * p.val 2 by
        rw [measureReal_def,pair_colors p _ _ ha,ENNReal.toReal_ofReal
          (mul_nonneg (p.property.1 _) (p.property.1 _))],
      show μ.real B = p.val 2 * p.val 1 by
        rw [measureReal_def,pair_colors p _ _ hb,ENNReal.toReal_ofReal
          (mul_nonneg (p.property.1 _) (p.property.1 _))]] at hm
  change μ.real _ = _
  linear_combination hm - 2 * p.val 1 * p.val 2 * triple_sum p

theorem void_bound (p : ColorProbTriple) (hn : 3 ≤ n) (r : ℝ)
    (hr : r = 2 * (p.val 0 * p.val 1 * p.val 2) + (p.val 1)^2 * p.val 2 +
      2 * p.val 1 * (p.val 2)^2) (hs : r ≤ 1/16) :
    (1-r/(1-8*r))^n ≤ (iidColors n p).toMeasure.real {x | ∀ i, ¬ marked x i} := by
  have hp := p.property.1
  have h : 0 ≤ r := by rw [hr]; have := hp 0; have := hp 1; have := hp 2; positivity
  have hd : 0 < 1-8*r := by linarith
  let q := r/(1-8*r)
  have hq : 0 ≤ q := div_nonneg h hd.le
  have hq' : q ≤ 2*r := (div_le_iff₀ hd).mpr (by nlinarith)
  have h1 : q ≤ 1 := by linarith
  have he : r ≤ q*(1-q)^4 := by
    calc
      r = q*(1-8*r) := (div_mul_cancel₀ _ hd.ne').symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hq
        nlinarith [sq_nonneg ((1-q)^2-1),sq_nonneg q]
  have H := avoid_ratio p q ⟨hq,h1⟩ (fun i => by rw [marked_mass p hn,← hr]; exact he)
    Finset.univ ∅ (Finset.empty_subset _)
  simpa [q] using H

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
