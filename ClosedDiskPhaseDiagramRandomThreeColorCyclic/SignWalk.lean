/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.RunBridge
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SiteClock

/-! # The embedded integer walk and its displacement -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n m : ℕ} [NeZero n] [NeZero m]

/-- Integer walk through zero with a periodically repeated word of increments. -/
def walkPath (y : Fin m → ℤ) (i : ℤ) : ℤ :=
  ∑ j ∈ Finset.Ico 0 i, y j - ∑ j ∈ Finset.Ico i 0, y j

theorem walk_step (y : Fin m → ℤ) (i : ℤ) :
    walkPath y (i+1) - walkPath y i = y i := by
  unfold walkPath
  by_cases hi : 0 ≤ i
  · have he : Finset.Ico 0 (i+1) = insert i (Finset.Ico 0 i) := by
      ext; simp; omega
    rw [he, Finset.sum_insert (by simp), Finset.Ico_eq_empty_of_le hi,
        Finset.Ico_eq_empty_of_le (show 0 ≤ i+1 by omega)]
    simp
  · have he : Finset.Ico i 0 = insert i (Finset.Ico (i+1) 0) := by
      ext; simp; omega
    rw [he, Finset.sum_insert (by simp), Finset.Ico_eq_empty_of_le (show i+1 ≤ 0 by omega),
        Finset.Ico_eq_empty_of_le (show i ≤ 0 by omega)]
    abel

theorem walk_period (y : Fin m → ℤ) (i : ℤ) :
    walkPath y (i+m) = walkPath y i + ∑ j, y j := by
  apply all_int_of_step (P := fun j => walkPath y (j+m) = walkPath y j + ∑ k, y k) _ _ i
  · have aux (k : ℕ) : walkPath y k = walkPath y 0 +
        ∑ j ∈ Finset.range k, y (j : Fin m) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, sub_eq_iff_eq_add.mp (walk_step y k), ih, Finset.sum_range_succ,
          Int.cast_natCast]
        abel
    rw [zero_add, aux, Finset.sum_range]
    simp
  intro j
  rw [show j+1+(m:ℤ) = j+m+1 by omega, sub_eq_iff_eq_add.mp (walk_step y (j+m)),
    sub_eq_iff_eq_add.mp (walk_step y j), Int.cast_add, Int.cast_natCast, Fin.natCast_self,
    add_zero]
  omega

theorem embedded_height {x : Fin n → Fin 3} {H : ℤ → ℤ}
    (hH : ∀ i : ℤ, H (i+1) - H i = edge x (i:Fin n))
    (hs : (activeSites (runCode Finset.univ x)).card = m)
    (y : Fin m → ℤ)
    (hy : ∀ i, runCode Finset.univ x
      ((activeSites (runCode Finset.univ x)).orderEmbOfFin hs (i+1)) = y i) :
    let t := siteClock ((activeSites (runCode Finset.univ x)).orderEmbOfFin hs)
    ∀ i, H (t i) = 3 * walkPath y i + H (t 0) := by
  intro t i
  have h := (bridge_samples hH (clock_strict _) (clock_range hs)).1
  apply all_int_of_step (P := fun j => H (t j) = 3 * walkPath y j + H (t 0)) _ _ i
  · simp [walkPath]
  intro j
  have hj := h j
  rw [clock_cast,Int.cast_add,Int.cast_one,hy] at hj
  unfold t
  have := walk_step y j
  omega

theorem embedded_winding {x : Fin n → Fin 3}
    (hs : (activeSites (runCode Finset.univ x)).card = m)
    (y : Fin m → ℤ)
    (hy : ∀ i, runCode Finset.univ x
      ((activeSites (runCode Finset.univ x)).orderEmbOfFin hs (i+1)) = y i) :
    winding x = 3 * ∑ i, y i := by
  have hh := embedded_height (walk_step (edge x)) hs y hy (0+m)
  rw [clock_period,walk_period,walk_period] at hh
  unfold winding
  have hz : walkPath y 0 = 0 := by simp [walkPath]
  omega

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
