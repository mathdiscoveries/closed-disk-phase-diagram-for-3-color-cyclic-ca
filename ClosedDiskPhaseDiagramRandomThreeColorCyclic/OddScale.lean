/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Screen

/-! # The odd-length mesh for the next deleted block -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Real Finset

theorem half_mesh {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun i => (↑((f i+1)/2:ℕ):ℝ) / f i) atTop (𝓝 (1/2)) := by
  have ht := tendsto_const_nhds (x := (1:ℝ)/2) |>.add
    ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp hf)
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hf.eventually (eventually_gt_atTop 0)] with i hi
    have h : (f i:ℝ) ≤ 2 * ↑((f i+1)/2:ℕ) := by
      exact_mod_cast (show f i ≤ 2*((f i+1)/2) by omega)
    field_simp
    linarith
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with i hi
  have h : 2 * (↑((f i+1)/2:ℕ):ℝ) ≤ f i + 1 := by
    exact_mod_cast (show 2*((f i+1)/2) ≤ f i+1 by omega)
  simp only [Function.comp_apply]
  field_simp
  linarith

theorem odd_mesh {f j : ℕ → ℕ} {x : ℝ} (hf : Tendsto f atTop atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/↑((f i+1)/2:ℕ)) atTop (𝓝 x)) :
    Tendsto (fun i => (↑(2*j i+1:ℕ):ℝ)/f i) atTop (𝓝 x) := by
  have ht := ((hj.mul (half_mesh hf)).const_mul 2).add
    ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp hf)
  rw [show 2*(x*(1/2))+0 = x by ring] at ht
  refine ht.congr' ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with i hi
  have : 0 < (f i+1)/2 := by omega
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  field_simp

theorem odd_ratio {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
    Tendsto (fun i => (↑(2*j i+1:ℕ):ℝ)/((j i:ℝ)+1)) atTop (𝓝 2) := by
  have h := (tendsto_const_nhds (x := (2:ℝ))).sub
    ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp
      (tendsto_atTop_mono (g := fun i => j i+1) (fun i => Nat.le_succ _) hj))
  rw [sub_zero] at h
  refine h.congr fun i => ?_
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  field_simp
  ring

theorem odd_scale (k n j r N : ℕ) (hr : 0 < r) (he : 2*j+1+r=n) :
    let L := 2*j+1
    ((N:ℝ)/n * ((L:ℝ)/((j:ℝ)+1)) *
      ((√((r:ℝ)/n))^k / (√((L:ℝ)/n) * √((r:ℝ)/n))) * total 1 L) * scale (k+1) r =
    (N:ℝ) * (scale k n / n * L * catalan j) := by
  have hn : 0 < n := by omega
  have ht := shape_scale k n (2*j+1) r (by omega) hr he
  have hs : (n:ℝ) * scale (k+2) n = scale k n := by
    rw [scale,scale,pow_add,sq_sqrt (by positivity)]
    field_simp
  rw [hs] at ht
  have hc : (j.centralBinom:ℝ) = ((j:ℝ)+1)*catalan j := by
    exact_mod_cast (succ_mul_catalan_eq_centralBinom j).symm
  dsimp only
  rw [total,(total_parity j).1,hc,← ht]
  field_simp

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
