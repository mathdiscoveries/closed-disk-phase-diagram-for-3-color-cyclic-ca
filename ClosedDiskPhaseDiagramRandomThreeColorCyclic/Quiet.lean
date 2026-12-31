/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BinaryGap
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Blocks

/-! # Records in the absence of transitions between the two rare colors -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n] {x : Fin n → Fin 3}

/-- The flat potential in Proposition 6.3 of the earlier written proof (sources/proof.md)
is valid on the entire ring
once the two exceptional types of edges are excluded. -/
theorem quiet_records (he : ∀ i, ¬ (x i = 1 ∧ x (i+1) = 2) ∧ ¬ (x i = 2 ∧ x (i+1) = 1))
    (hh : ∃ i, x i = 1) (i : ℤ) :
    i ∈ records (height x) ↔ x (i : Fin n) = 1 := by
  let u : Fin 3 → ℤ := ![0,1,-1]
  have hd (j) : edge x j = u (x (j+1)) - u (x j) := by
    exact (by decide : ∀ a b : Fin 3, (¬ (a = 1 ∧ b = 2) ∧ ¬ (a = 2 ∧ b = 1)) →
      (if b = a then (0:ℤ) else if b = a+1 then 1 else -1) =
        (![0,1,-1] : Fin 3 → ℤ) b - (![0,1,-1] : Fin 3 → ℤ) a) _ _ (he j)
  have hw : winding x = 0 := by
    simp_rw [winding,hd,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) (fun j => u (x j)))
  have ho : oriented x = x := by simp [oriented, hw]
  have ht (j : ℤ) : height x j - u (x j) = height x 0 - u (x 0) := by
    refine all_int_of_step (P := fun z => height x z - u (x z) = height x 0 - u (x 0))
      (by simp) (fun k => ?_) j
    have hd' := height_step x k
    rw [ho,hd] at hd'
    simp only [Int.cast_add,Int.cast_one]
    omega
  constructor
  · intro hi
    obtain ⟨j,hj⟩ := hh
    let k : ℤ := i - (((i : Fin n) - j).val : ℤ)
    have hk : (k : Fin n) = j := by simp [k]
    have hu : u (x k) = 1 := by simp [u,hk,hj]
    have hm := hi k (sub_le_self _ (by positivity))
    apply (show ∀ a, 1 ≤ u a → a = 1 by unfold u; decide) (x i)
    linarith [ht i,ht k]
  intro hi j _
  have hu : u (x i) = 1 := by simp [u,hi]
  have hv : u (x j) ≤ 1 := (show ∀ a, u a ≤ 1 by unfold u; decide) _
  linarith [ht i,ht j]

theorem quiet_projection (hn : 3 ≤ n)
    (he : ∀ i, ¬ (x i = 1 ∧ x (i+1) = 2) ∧ ¬ (x i = 2 ∧ x (i+1) = 1))
    (hh : ∃ i, x i = 1) :
    scaled x = scaled (fun j => if x j = 1 then 1 else 0) := by
  let y : Fin n → Fin 3 := fun j => if x j = 1 then 1 else 0
  have hy (j) : y j = 0 ∨ y j = 0+1 := by unfold y; split <;> simp
  have hh' : ∃ i, y i = 0+1 := by simpa [y] using hh
  have hr : records (height x) = records (height y) := by
    ext i
    rw [quiet_records he hh,binary_records hy hh']
    simp [y]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ht,_,_,_⟩ := deterministic_transient n hn x
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ht',_,_,_⟩ := deterministic_transient n hn y
  unfold recordGaps at ht ht'
  rw [hr] at ht
  change scaled x = scaled y
  rw [scaled,scaled,ht,ht']

/-- Conversion of the block event of Lemma 0.1 of sources/proof.md to the transient estimate
used in both parts of Proposition 6.3, both numbered as in that earlier written proof. -/
theorem covered_bound (hn : 3 ≤ n) {ε : ℝ} (hε : ε ∈ Set.Ioo (0:ℝ) (1/2))
    (hL : 1 ≤ ⌊ε*n/2⌋₊) (a : Fin 3)
    (hr : (∃ i, x i = a) → ∀ i : ℤ, i ∈ records (height x) ↔ x i = a)
    (hb : ∀ r : ℕ, r < ⌈(n:ℝ)/⌊ε*n/2⌋₊⌉₊ → ∃ j : ℕ, j < ⌊ε*n/2⌋₊ ∧
      x (((r:ℤ)*⌊ε*n/2⌋₊ + j : ℤ) : Fin n) = a) : (scaled x).val ≤ ε := by
  let A := {i : ℤ | x (i : Fin n) = a}
  have hA (i : ℤ) : i % n ∈ A ↔ x i = a := by
    change x ((i % n : ℤ) : Fin n) = a ↔ _
    rw [Int.emod_def]
    simp
  obtain ⟨_,_,_,_,hcover⟩ := cyclic_block_cover n hn ε hε hL
  obtain ⟨hne,hgap⟩ := hcover A (by simpa only [hA] using hb)
  obtain ⟨k,hk⟩ := hne
  have he := hr ⟨k,hk⟩
  obtain ⟨_,_,_,_,_,_,_,hmax,_⟩ := deterministic_transient n hn x
  obtain ⟨hpos,i,hi,hj,hnone⟩ := hmax.1
  have hu := (hgap i _ ((hA _).mpr ((he _).mp hi)) ((hA _).mpr ((he _).mp hj))
    (by omega) (fun j h₁ h₂ hj' => hnone j ⟨h₁,h₂⟩ ((he _).mpr ((hA _).mp hj')))).2
  rw [add_sub_cancel_left,Int.cast_natCast] at hu
  exact (gap_scale hn x).1.trans ((div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr hu)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
