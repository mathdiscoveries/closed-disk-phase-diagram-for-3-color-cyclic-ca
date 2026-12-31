/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Phase
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Weights

/-! # Realization of every point of the closed disk -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem phase_boundary (p : ℕ → ColorProbTriple) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ᶠ n in atTop, (p n).val = ![1-b/n,b/n,0]) :
    Tendsto (fun n => intensity n (p n)) atTop (𝓝 0) ∧
    Tendsto (fun n => phase n (p n)) atTop (𝓝 (turn b)) := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [h] with n he
    simp [intensity, he]
  have hv := tendsto_const_div_atTop_nhds_zero_nat b
  have ht := (((tendsto_const_nhds (x := (1:ℝ))).sub hv).pow 2).mul_const b
  rw [sub_zero, one_pow, one_mul] at ht
  apply (turn_limit hb ht).congr'
  filter_upwards [h, hv.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    eventually_gt_atTop 0] with n he hv' hn
  have hn' : 0 < (n:ℝ) := by positivity
  have h₀ : spike n (p n) 0 = (1-b/n)^2 * b := by
    rw [spike, he, ite_eq_left (show ![1-b/n,b/n,0] (0+1 : Fin 3) ≤ 1/2 from hv'.le)]
    change n * (1-b/n)^2 * (b/n) = _
    field_simp
  have h₁ : spike n (p n) 1 = 0 := by
    rw [spike, he]
    split
    · exact mul_zero _
    rfl
  have h₂ : spike n (p n) 2 = 0 := by
    rw [spike, he]
    split
    · simp
    rfl
  rw [phase_factor, h₀, h₁, h₂, turn_zero, mul_one, mul_one]

/-- All four constructions in the paper's theorem on complete explicit realization,
up to convergence of the invariant. -/
theorem realize_coordinate (z : Disk) :
    ∃ p : ℕ → ColorProbTriple, (∀ n, (p n).val = realizingWeights z n) ∧
      Tendsto (fun n => diskInvariant n (p n)) atTop (𝓝 z) := by
  let p := fun n => (⟨realizingWeights z n, weights_valid z n⟩ : ColorProbTriple)
  refine ⟨p, fun _ => rfl, ?_⟩
  by_cases hz : z = 0
  · rw [hz, disk_zero_iff]
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (by norm_num : (0:ℝ) < 1/3)
    simpa only [p, intensity, realizingWeights, ite_eq_left hz] using
      (ht.atTop_mul_const (by norm_num : (0:ℝ) < 1/3)).atTop_mul_const
        (by norm_num : (0:ℝ) < 1/3)
  let a : ℝ := lambdaOf z
  let b : ℝ := muOf z
  have ha : 0 ≤ a := (lambdaOf z).property
  have hb : 0 ≤ b := (muOf z).property
  suffices h : Tendsto (fun n => intensity n (p n)) atTop (𝓝 a) ∧ Tendsto (fun n => phase n (p n)) atTop (𝓝 (turn b)) from polar_limit z hz p h.1 h.2 
  all_goals
    by_cases h₀ : a = 0
    · have hd : ∀ᶠ n in atTop, (p n).val = ![1-b/n,b/n,0] := by
        filter_upwards [eventually_ge_atTop (max 3 ⌈2*b⌉₊)] with n hn
        dsimp [a,b] at h₀ hn ⊢
        simp only [p, realizingWeights, ite_eq_right hz, ite_eq_left h₀, ite_eq_left hn]
      have ht := phase_boundary p b hb hd
      simpa only [h₀] using ht
    have hap := lt_of_le_of_ne ha (Ne.symm h₀)
    by_cases h₁ : b = 0
    · have hd : ∀ᶠ n in atTop, (p n).val =
          ![1-2*Real.sqrt (a/n),Real.sqrt (a/n),Real.sqrt (a/n)] := by
        filter_upwards [eventually_ge_atTop (max 3 ⌈9*a⌉₊)] with n hn
        dsimp [a,b] at h₀ h₁ hn ⊢
        simp only [p, realizingWeights, ite_eq_right hz, ite_eq_right h₀, ite_eq_left h₁,
          ite_eq_left hn]
      have ht := phase_sqrt p a hap hd
      simpa only [h₁] using ht
    have hbp := lt_of_le_of_ne hb (Ne.symm h₁)
    let q := b/(a+b)
    let c := (a+b)^2/b
    let u := a/(a+b)
    have hd : ∀ᶠ n in atTop, (p n).val = ![u,q-c/n,c/n] := by
      filter_upwards [eventually_ge_atTop (max 3 ⌈2*c/q⌉₊)] with n hn
      dsimp [u,c,q,a,b] at h₀ h₁ hn ⊢
      simp only [p, realizingWeights, ite_eq_right hz, ite_eq_right h₀, ite_eq_right h₁,
        ite_eq_left hn]
    have ht := phase_dense p u q c (by unfold u; positivity) (by unfold q; positivity)
      (by unfold c; positivity) hd
    rw [show u*q*c = a by unfold u q c; field_simp, show q^2*c = b by unfold q c; field_simp] at ht
    exact ht

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
