/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ValleyMass

/-! # Trials for a record-free interval in a segment of the ring -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


open Fin.CommRing

theorem tau_shift {n : ℕ} [NeZero n] (x : Fin n → Fin 3) (u : Fin n) :
    tau (fun i => x (u+i)) = tau x := by
  have hi (k : ℕ) : step^[k] (fun i => x (u+i)) = fun i => step^[k] x (u+i) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      ext1 i
      simp only [step,← add_assoc,← add_sub_assoc]
  unfold tau
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq,hi,funext_iff]
  exact exists_congr fun s => and_congr_right fun _ =>
    ⟨fun h j => by simpa using h (j-u),fun h j => h _⟩

/-- A segment whose occurrence forces a long transient in any containing ring. -/
def trial (m : ℕ) : Set (Fin (5*m) → Fin 3) :=
  {y | ∀ (n : ℕ) [NeZero n], 3 ≤ n → 5*m ≤ n → ∀ x : Fin n → Fin 3,
    (∀ j : Fin (5*m), x (j.val : Fin n) = y j) → m ≤ 2 * tau x}

theorem trial_mass (p : ColorProbTriple) {k : ℕ}
    (hi : 3 ≤ (k:ℝ) * (p.val 0 * p.val 1 * p.val 2)) :
    let m := 4*(k+2)
    ((1/3)^8 * (1 - Real.exp (-1)) / 8)^5 ≤
      (iidColors (5*m) p).toMeasure.real (trial m) := by
  let m := 4*(k+2)
  obtain ⟨a,ha⟩ := large_color p
  have h0 := p.property.1 0
  have h1 := p.property.1 1
  have h2 := p.property.1 2
  have hd' : 1 ≤ k * (p.val a * (p.val 0 * p.val 1 * p.val 2)) := by
    rw [← mul_assoc,mul_right_comm]
    nlinarith
  let μ := (iidColors m p).toMeasure
  let B := {y : Fin m → Fin 3 | downLoop a y}
  obtain ⟨v,hl,hu⟩ := finite_median μ B excess
  let A := fun i : Fin 5 => {y | y ∈ B ∧ (if i = 2 then excess y ≤ v else v ≤ excess y)}
  let D := (1/3)^8 * (1 - Real.exp (-1)) / 8
  have he : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hD : D ≤ μ.real B / 2 := by
    have h := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha 8)
      he.le).trans (descent_mass p a hd')
    change _ ≤ 4 * μ.real B at h
    unfold D
    linarith
  have hA (i : Fin 5) : D ≤ μ.real (A i) := by
    by_cases h : i = 2
    · simpa only [A,ite_eq_left h] using hD.trans hl
    simpa only [A,ite_eq_right h] using hD.trans hu
  have hm : 5*m ≤ 5*m := le_rfl
  calc
    D^5 = ∏ _i : Fin 5, D := by simp
    _ ≤ ∏ i, μ.real (A i) :=
      Finset.prod_le_prod₀ (fun _ _ => by unfold D; positivity) (fun i _ => hA i)
    _ = _ := (block_mass p _ (five_disjoint hm) A).symm
    _ ≤ _ := by
      refine measureReal_mono ?_
      intro y hy n _ hn hmn x hx
      apply valley_time hn
      apply valley hmn (a := a) (v := v)
      intro i
      have he : x ∘ fiveSites hmn i = y ∘ fiveSites hm i := by
        funext j
        have h := hx (fiveSites hm i j)
        have e : ((fiveSites hm i j).val : Fin n) = fiveSites hmn i j := by
          apply Fin.ext
          rw [Fin.val_natCast,Nat.mod_eq_of_lt ((fiveSites hm i j).isLt.trans_le hmn)]
          rfl
        rw [e] at h
        exact h
      rw [he]
      exact hy i

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
