/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.GridLower
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ForestSplit
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BetaScale

/-! # Scaling the counts and the one-boundary case -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Real Finset

/-- The power of n and the word probability removed in the limiting recurrence. -/
def scale (k n : ℕ) : ℝ := n / ((√(n:ℝ))^k * 2^n)

theorem scale_nonneg (k n : ℕ) : 0 ≤ scale k n := by unfold scale; positivity

/-- Unrestricted normalized mass with k boundaries marked. -/
def total (k n : ℕ) : ℝ := scale k n * pool k n (fun _ => True)

theorem total_nonneg (k n : ℕ) : 0 ≤ total k n :=
  mul_nonneg (scale_nonneg _ _) (pool_nonneg _ _ _)

theorem total_value {n : ℕ} (hn : 0 < n) :
    total 1 n = √(n:ℝ) * central (n/2) / 2 := by
  have h : scale 1 n = √(n:ℝ) / 2^n := by
    rw [scale,pow_one]
    field_simp
    rw [sq_sqrt (by positivity)]
  rw [total,h]
  rcases Nat.even_or_odd n with ⟨r,he⟩|⟨r,he⟩
  · obtain _|r := r
    · omega
    rw [show n = 2*r+2 by omega,(total_parity r).2,show (2*r+2)/2 = r+1 by omega,
      central,pow_add,pow_mul,show (2:ℝ)^2 = 4 by norm_num,pow_succ]
    ring
  rw [he,(total_parity r).1,show (2*r+1)/2 = r by omega,central,pow_succ,pow_mul,
    show (2:ℝ)^2 = 4 by norm_num]
  ring

theorem total_limit : Tendsto (total 1) atTop (𝓝 (coeff 1)) := by
  have ht : Tendsto (fun n : ℕ => n/2) atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop (2*m)).mono fun n hn => by omega
  have he : Tendsto (fun n : ℕ => (n:ℝ)/(2*↑(n/2:ℕ)+1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)))
    rw [sub_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hl : 2*(↑(n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
      calc
        1 - 1 / (n:ℝ) ≤ n / ((n:ℝ)+1) := by field_simp; linarith
        _ ≤ _ := by gcongr
    filter_upwards with n
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  have hw := (he.sqrt.mul (central_scale.comp ht)).div_const 2
  rw [sqrt_one,one_mul,← coeff_one] at hw
  refine hw.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,total_value hn,sqrt_div (by positivity : 0 ≤ (n:ℝ))]
  field_simp

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
