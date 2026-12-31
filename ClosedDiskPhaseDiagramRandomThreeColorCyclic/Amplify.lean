/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ValleyTrial

/-! # Independent trials exclude an atom at zero at high intensity -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


open Fin.CommRing

theorem trial_bound {n r : ℕ} (hr : 0 < r) (hn : 120*r ≤ n)
    (p : ColorProbTriple) (hi : 240*r ≤ intensity n p) :
    (lawScaledTransient n p).toMeasure.real {t | t.val < 1/(20*r)} ≤
      (1 - ((1/3)^8 * (1 - Real.exp (-1)) / 8)^5)^r := by
  have hn' : 3 ≤ n := by omega
  let : NeZero n := ⟨by omega⟩
  let k := n/r/40
  let m := 4*(k+2)
  have hq : 120 ≤ n/r := (Nat.le_div_iff_mul_le hr).mpr hn
  have hm : r*(5*m) ≤ n := by
    rw [mul_comm]
    apply (Nat.le_div_iff_mul_le hr).mp
    unfold m k
    omega
  have hnq : n ≤ r*(80*k) := calc
    n ≤ (n/r+1)*r := ((Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)).le
    _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by unfold k; omega)
  have hpos : 0 < (r:ℝ) := by positivity
  have hk : 3 ≤ (k:ℝ) * (p.val 0 * p.val 1 * p.val 2) := by
    have h0 := p.property.1 0
    have h1 := p.property.1 1
    have h2 := p.property.1 2
    have he : (n:ℝ) ≤ r*(80*(k:ℝ)) := by exact_mod_cast hnq
    apply le_of_mul_le_mul_left _ hpos
    unfold intensity at hi
    linarith [mul_le_mul_of_nonneg_right he
      (show 0 ≤ p.val 0 * p.val 1 * p.val 2 by positivity)]
  let e := fun i : Fin r => fun j : Fin (5*m) =>
    Fin.castLE hm (finProdFinEquiv (i,j))
  have he : Function.Injective (Function.uncurry e) :=
    (Fin.castLE_injective hm).comp finProdFinEquiv.injective
  let ν := (iidColors (5*m) p).toMeasure
  have ht : ν.real (trial m)ᶜ ≤ 1 - ((1/3)^8 * (1 - Real.exp (-1)) / 8)^5 := by
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    exact sub_le_sub_left (trial_mass p hk) 1
  apply le_trans _ (pow_le_pow_left₀ measureReal_nonneg ht r)
  have hop : IsOpen {t : TimePoint | t.val < 1/(20*r)} :=
    isOpen_lt continuous_subtype_val continuous_const
  have hb := block_mass p e he (fun _ => (trial m)ᶜ)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hb
  rw [Measure.real,scaled_apply p _ hop.measurableSet,← hb]
  refine measureReal_mono ?_
  intro x hx i hy
  let u : Fin n := ↑(i.val*(5*m))
  have hu : m ≤ 2*tau (fun j => x (u+j)) := by
    apply hy n hn' (by nlinarith) (fun j => x (u+j))
    intro j
    change x (u + (j.val : Fin n)) = x (e i j)
    congr 1
    unfold u
    rw [← Nat.cast_add,← Fin.cast_val_eq_self (e i j)]
    simp [e,finProdFinEquiv]
    ring
  rw [tau_shift] at hu
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,heq⟩ := deterministic_transient n hn' x
  change (scaled x).val < 1/(20*r) at hx
  rw [heq,div_lt_div_iff₀ (by positivity) (by positivity)] at hx
  have hb' : 80*k ≤ 20*(2*tau x) := by unfold m at hu; omega
  have hl : (n:ℝ) ≤ (r:ℝ)*(20*(2*(tau x:ℝ))) := by
    exact_mod_cast hnq.trans (Nat.mul_le_mul_left r hb')
  linarith

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
