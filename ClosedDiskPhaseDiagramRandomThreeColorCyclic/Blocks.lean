/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Definitions

/-! # Cyclic block cover for estimates of empty arcs -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


/-- The first grid point weakly after a site, allowing a wrap to the origin. -/
theorem grid_block (n L : ℕ) (hn : 0 < n) (hL : 0 < L)
    (a : ℤ) :
    ∃ r : ℕ, r < ⌈(n:ℝ)/L⌉₊ ∧
      ∀ j : ℕ, j < L → ∃ i : ℕ, i < 2*L ∧
        (a+i : ℤ) % n = ((r:ℤ)*L+j) % n := by
  let b := (a % n).toNat
  have hn' : 0 < (n:ℤ) := by exact_mod_cast hn
  have hb : (b:ℤ) = a % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
  have hbn : b < n := by exact_mod_cast (hb ▸ Int.emod_lt_of_pos a hn' : (b:ℤ) < n)
  let r := ⌈(b:ℝ)/L⌉₊
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have hr : b ≤ r*L := by
    exact_mod_cast (div_le_iff₀ hl).mp (Nat.le_ceil ((b:ℝ)/L))
  have hs : r*L < b+L := by
    have ht := (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (show 0 ≤ (b:ℝ)/L by positivity)) hl)
    rw [add_mul,div_mul_cancel₀ _ hl.ne',one_mul] at ht
    exact_mod_cast ht
  have he (i : ℕ) : (a+i : ℤ) % n = ((b:ℤ)+i) % n := by
    rw [hb,Int.emod_add_emod]
  by_cases h : r*L < n
  · refine ⟨r,Nat.lt_ceil.mpr ((lt_div_iff₀ hl).mpr (by exact_mod_cast h)),?_⟩
    intro j hj
    refine ⟨r*L+j-b,by omega,?_⟩
    rw [he,Nat.cast_sub (by omega : b ≤ r*L+j),Nat.cast_add,Nat.cast_mul]
    congr 1
    omega
  · refine ⟨0,Nat.lt_ceil.mpr (by push_cast; positivity),?_⟩
    intro j hj
    refine ⟨n+j-b,by omega,?_⟩
    rw [he,Nat.cast_sub (by omega : b ≤ n+j),Nat.cast_add]
    rw [show (b:ℤ) + (n+j-b) = j+n by omega,Int.add_emod_right]
    simp

/-- Lemma 0.1 of the earlier written proof (sources/proof.md).
Blocks starting at multiples of L cover the prescribed arcs
in the sense of containment. Hitting each block bounds the next gap on
the periodic lift, including gaps across the origin. -/
theorem cyclic_block_cover (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (hε : ε ∈ Set.Ioo (0:ℝ) (1/2))
    (hL : 1 ≤ ⌊ε*n/2⌋₊) :
    let L := ⌊ε*n/2⌋₊
    let K := ⌈(n:ℝ)/L⌉₊
    (K:ℝ) ≤ 4/ε+1 ∧ 2*L ≤ ⌊ε*n⌋₊ ∧ 2*L < n ∧
    (∀ a : ℤ, ∃ r : ℕ, r < K ∧ ∀ j : ℕ, j < L →
      ∃ i : ℕ, i < ⌊ε*n⌋₊ ∧ (a+i : ℤ) % n = ((r:ℤ)*L+j) % n) ∧
    (∀ A : Set ℤ, (∀ r : ℕ, r < K → ∃ j : ℕ, j < L ∧ ((r:ℤ)*L+j) % n ∈ A) →
      A.Nonempty ∧ ∀ x y : ℤ, x % n ∈ A → y % n ∈ A → x < y →
        (∀ z : ℤ, x < z → z < y → z % n ∉ A) →
        y-x ≤ 2*L ∧ ((y-x:ℤ):ℝ) ≤ ε*n) := by
  intro L K
  have hn' : 0 < n := by omega
  have he := hε.1
  have ht := hε.2
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hp : 0 < (L:ℝ) := by linarith
  have hb : 2*(L:ℝ) ≤ ε*n := by
    have : (L:ℝ) ≤ ε*n/2 := Nat.floor_le (by positivity)
    linarith
  have hc : 2*L ≤ ⌊ε*n⌋₊ := Nat.le_floor (by push_cast; exact hb)
  refine ⟨?_,hc,?_,?_,?_⟩
  · apply le_trans (Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)/L by positivity)).le
    apply add_le_add_left
    rw [div_le_div_iff₀ hp he]
    have h : ε*n/2 < (L:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  · have : 2*(L:ℝ) < n := by nlinarith
    exact_mod_cast this
  · intro a
    obtain ⟨r,hr,hh⟩ := grid_block n L hn' hL a
    refine ⟨r,hr,fun j hj => ?_⟩
    obtain ⟨i,hi,heq⟩ := hh j hj
    exact ⟨i,hi.trans_le hc,heq⟩
  · intro A hA
    have hit (a : ℤ) : ∃ i : ℕ, i < 2*L ∧ (a+i:ℤ) % n ∈ A := by
      obtain ⟨r,hr,hh⟩ := grid_block n L hn' hL a
      obtain ⟨j,hj,hjA⟩ := hA r hr
      obtain ⟨i,hi,heq⟩ := hh j hj
      exact ⟨i,hi,heq.symm ▸ hjA⟩
    obtain ⟨i,_,hi⟩ := hit 0
    refine ⟨⟨_,hi⟩,?_⟩
    intro x y _ _ _ gap
    obtain ⟨j,hj,hjA⟩ := hit (x+1)
    have hh : y ≤ x+1+j := le_of_not_gt fun h => gap _ (by omega) h hjA
    have hg : y-x ≤ 2*(L:ℤ) := by omega
    exact ⟨hg,le_trans (by exact_mod_cast hg : ((y-x:ℤ):ℝ) ≤ 2*L) hb⟩

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
