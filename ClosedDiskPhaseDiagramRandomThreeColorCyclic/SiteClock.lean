/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PrefixNet

/-! # Increasing periodic enumeration of a nonempty subset of the ring -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n m : ℕ} [NeZero n] [NeZero m]

omit [NeZero n] [NeZero m] in
theorem prefix_rank {S : Finset (Fin n)} (hs : S.card = m) (j : Fin m) :
    (prefixSites n (S.orderEmbOfFin hs j).val ∩ S).card = j.val := by
  have he : prefixSites n (S.orderEmbOfFin hs j).val ∩ S =
      (Finset.Iio j).image (S.orderEmbOfFin hs) := by
    ext i
    rw [Finset.mem_inter,Finset.mem_image]
    constructor
    · rintro ⟨hi,hi'⟩
      obtain ⟨k,rfl⟩ := (show i ∈ Set.range (S.orderEmbOfFin hs) by simpa using hi')
      exact ⟨k,Finset.mem_Iio.mpr ((S.orderEmbOfFin hs).lt_iff_lt.mp
        (Finset.mem_filter.mp hi).2),rfl⟩
    rintro ⟨k,hk,rfl⟩
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (S.orderEmbOfFin hs).strictMono (Finset.mem_Iio.mp hk)⟩,S.orderEmbOfFin_mem _ _⟩
  rw [he,Finset.card_image_of_injective _ (S.orderEmbOfFin hs).injective,Fin.card_Iio]

/-- Extend an ordered list of sites to the universal cover by repeating it each lap. -/
def siteClock (e : Fin m ↪o Fin n) (i : ℤ) : ℤ := (e i).val + (i / m) * n

omit [NeZero n] in
theorem clock_period (e : Fin m ↪o Fin n) (i : ℤ) :
    siteClock e (i+m) = siteClock e i + n := by
  have hm := NeZero.pos m
  simp [siteClock,Int.add_ediv_of_dvd_right,Int.ediv_self (by positivity : (m:ℤ) ≠ 0)]
  ring

theorem clock_cast (e : Fin m ↪o Fin n) (i : ℤ) : (siteClock e i : Fin n) = e i := by
  simp [siteClock]

theorem fin_lap (i : ℤ) : (↑(i:Fin m).val : ℤ) + i/m * m = i := by
  have hm := NeZero.pos m
  rw [← site_cast,Fin.ofNat,Fin.val_mk,Nat.mod_eq_of_lt (by
    have := Int.emod_lt_of_pos i (by positivity : 0 < (m:ℤ))
    omega),Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),mul_comm]
  exact Int.emod_add_mul_ediv i m

omit [NeZero n] in
theorem clock_strict (e : Fin m ↪o Fin n) : StrictMono (siteClock e) := by
  intro i j hij
  have hl : i/(m:ℤ) ≤ j/m := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_right (show j/(m:ℤ)+1 ≤ i/m by omega)
      (by positivity : (0:ℤ) ≤ m)
    rw [add_mul,one_mul] at hmul
    have hi := fin_lap (m := m) i
    have hj := fin_lap (m := m) j
    omega
  unfold siteClock
  rcases hl.eq_or_lt with h|h
  · rw [h]
    apply add_lt_add_left
    have hi := fin_lap (m := m) i
    rw [h] at hi
    have hj := fin_lap (m := m) j
    exact_mod_cast (show (e i).val < (e j).val from e.strictMono (by rw [Fin.lt_def]; omega))
  have := mul_le_mul_of_nonneg_right (show i/(m:ℤ)+1 ≤ j/m by omega)
    (by positivity : (0:ℤ) ≤ n)
  rw [add_mul,one_mul] at this
  omega

theorem clock_range {S : Finset (Fin n)} (hs : S.card = m) (u : ℤ) :
    (u:Fin n) ∈ S ↔ ∃ i, siteClock (S.orderEmbOfFin hs) i = u := by
  constructor
  · intro hu
    obtain ⟨j,hj⟩ := (show (u:Fin n) ∈ Set.range (S.orderEmbOfFin hs) by simpa using hu)
    refine ⟨j.val + u/n*m,?_⟩
    have hv : (j.val:ℤ)/m = 0 := Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast j.isLt)
    have hm := NeZero.pos m
    rw [siteClock,Int.add_mul_ediv_right _ _ (by positivity : (m:ℤ) ≠ 0),hv,zero_add]
    simpa [hj]
      using fin_lap (m := n) u
  rintro ⟨i,rfl⟩
  rw [clock_cast]
  exact S.orderEmbOfFin_mem _ _

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
