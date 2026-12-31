/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.MarkLower
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BaseGap

/-! # Upper estimate for the transient using the stopping rule -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n] {x : Fin n → Fin 3} {k : Counts}
  {v : Mark k → Fin n} {g : Mark k → ℝ} {L : ℕ}
  (hg : ∀ i, g i ∈ Set.Ico (0:ℝ) 1)
  (hv : Function.Injective v)
  (he : ∀ j, marked (oriented x) j ↔ ∃ l, v l = j)
  (hj : ∀ l, jump (oriented x) (v l) = sign k l)
  (ho : ∀ i l j, forwardSteps (v i) (v l) < forwardSteps (v i) (v j) ↔
    arc k g i l < arc k g i j)
  (ha : ∀ i j, |(forwardSteps (v i) (v j) : ℝ) / n - arc k g i j| ≤ 1/n)
  (hd : ∀ a : ℤ, ∃ j : ℤ, a < j ∧ j ≤ a+L ∧ oriented x j = 1)
  (hsep : ∀ i j : ℤ, marked (oriented x) i → i < j → j ≤ i+L →
      ¬ marked (oriented x) j)
include hg hv he hj ho ha hd hsep

theorem mark_upper (hn : 3 ≤ n) :
    (scaled x).val ≤ (stepSpikeMax k g).val + (2*(L:ℝ)+2)/n := by
  let t := (stepSpikeMax k g).val
  have hn' : 0 < (n:ℝ) := by positivity
  have ht := (stepSpikeMax k g).property.1
  by_cases hu : 1 ≤ t
  · exact (scaled x).property.2.trans (hu.trans (le_add_of_nonneg_right (by positivity)))
  let D := ⌊t*n+1⌋₊
  have hgap : sSup (recordGaps (height x)) ≤ D + 2*L + 1 := by
    apply base_gap hd hsep
    intro a hm hne
    obtain ⟨i,hi⟩ := (he _).mp hm
    have hsi : jump (oriented x) a = sign k i := by rw [← hi,hj]
    rw [hsi] at hne
    obtain ⟨j,hs,hb,hj'⟩ := (stop_le hg ht (lt_of_not_ge hu)).mp le_rfl i hne
    let r := forwardSteps (v i) (v j)
    obtain ⟨hr,hrn,hrj⟩ := forward_bounds (v i) (v j)
    have hr' : r ≤ D := by
      apply Nat.le_floor
      have hle : (r:ℝ) / n ≤ t + 1/n := by
        unfold t r; linarith [(abs_le.mp (ha i j)).2]
      rw [div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne'] at hle
      exact hle
    have ha' : ((a+r : ℤ) : Fin n) = v j := by rw [Int.cast_add,Int.cast_natCast,← hi]; exact hrj
    have hsj : jump (oriented x) ((a+r:ℤ):Fin n) = sign k j := by rw [ha',hj]
    change 0 < r at hr
    change r ≤ n at hrn
    refine ⟨a+r,by omega,by omega,(mark_balance hv he hj ho i j hi.symm ha'
      (by omega) (by omega)).mp hb,?_⟩
    rw [hsj,hsi]
    exact hs.imp_right (fun hh => ⟨hh.1,hh.2,(he _).mpr ⟨j,ha'.symm⟩⟩)
  have hd' : (D:ℝ) ≤ t*n+1 := Nat.floor_le (by unfold t; positivity)
  have hle : (↑(sSup (recordGaps (height x))) : ℝ) ≤ (D:ℝ) + 2*L + 1 := by
    exact_mod_cast hgap
  refine (gap_scale hn x).1.trans ?_
  rw [div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne']
  unfold t at hd'
  linarith

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
