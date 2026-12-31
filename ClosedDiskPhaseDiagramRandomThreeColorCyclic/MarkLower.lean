/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.MarkBalance
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BinaryGap

/-! # Lower estimate for the transient using the stopping rule -/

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

theorem mark_lower (hn : 3 ≤ n) :
    (stepSpikeMax k g).val ≤ (scaled x).val + 2/n := by
  let t := (scaled x).val + 2/n
  by_cases ht : 1 ≤ t
  · exact (stepSpikeMax k g).property.2.trans ht
  have ht' : 0 ≤ t := add_nonneg (scaled x).property.1 (by positivity)
  apply (stop_le hg ht' (lt_of_not_ge ht)).mpr
  intro i hi
  let a : ℤ := (v i).val
  have hai : (a:Fin n) = v i := by simp [a]
  have hmi := (he (a:Fin n)).mpr ⟨i,hai.symm⟩
  have hsi : jump (oriented x) a = sign k i := by rw [hai,hj]
  have high : ∃ u ≤ a, baseHeight x a ≤ height x u := by
    obtain ⟨u,hu,hu',hc⟩ := hd (a-L-1)
    have hb : baseHeight x a = baseHeight x u := by
      suffices ∀ j : ℤ, u ≤ j → j ≤ a → baseHeight x j = baseHeight x u from
        this a (by omega) le_rfl
      intro j hj
      induction j,hj using climb with
      | base => exact fun _ => rfl
      | succ j hju ih =>
        intro hja
        have hzero : jump (oriented x) j = 0 := by
          by_contra h
          exact hsep j a ((offset_bounds (oriented x) j).2.2.2.2.1 h)
            (by omega) (by omega) hmi
        rw [base_step,hzero,ih (by omega),mul_zero,add_zero]
    refine ⟨u,by omega,?_⟩
    rw [hb,baseHeight,(offset_bounds (oriented x) u).2.2.1 hc]
    omega
  obtain ⟨b,hl,hu,hm,hb,hs⟩ := base_cross a hmi (by rw [hsi]; exact hi) (fun _ => high)
  obtain ⟨j,hj'⟩ := (he _).mp hm
  have hsj : jump (oriented x) b = sign k j := by rw [← hj',hj]
  have hbn := (gap_max (NeZero.pos n) (abs_nonneg _) (height_period x)).2
  have hbn' : b ≤ a+n := by omega
  rw [hsi,hsj] at hs
  refine ⟨j,hs,(mark_balance hv he hj ho _ _ hai hj'.symm hl hbn').mpr hb,?_⟩
  have hdist := integer_arc (n := n) hl hbn'
  rw [hai,← hj'] at hdist
  have hle : forwardSteps (v i) (v j) ≤ sSup (recordGaps (height x)) := by omega
  have ht'' := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hle)
    (Nat.cast_nonneg (α := ℝ) n)
  unfold t
  rw [show (2:ℝ)/n = 1/n + 1/n by ring]
  linarith [(abs_le.mp (ha i j)).1,(gap_scale hn x).2]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
