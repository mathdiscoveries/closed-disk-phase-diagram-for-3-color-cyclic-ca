/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.LowPhase

/-! # Cyclic alignment of limiting densities for finite intensity -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing

theorem align_color (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : x 0 + x 1 + x 2 = 1)
    (hz : ¬ (0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2)) :
    ∃ j : Fin 3, 0 < x (0+j) ∧ x (2+j) = 0 ∧ x (0+j)+x (1+j) = 1 := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  rcases h0.eq_or_lt with hu|hu
  · rcases h1.eq_or_lt with hv|hv
    · exact ⟨2,show 0 < x 2 by linarith, hv.symm, show x 2 + x 0 = 1 by linarith⟩
    exact ⟨1,hv,hu.symm,show x 1 + x 2 = 1 by linarith⟩
  rcases h2.eq_or_lt with hw|hw
  · exact ⟨0,hu,hw.symm,show x 0 + x 1 = 1 by linarith⟩
  have hv := le_antisymm (not_lt.mp fun h => hz ⟨hu,h,hw⟩) h1
  exact ⟨2,hw,hv,show x 2 + x 0 = 1 by linarith⟩

theorem aligned_limit (a b : ℝ≥0)
    (aligned : ∀ (f : ℕ → ℕ) (p : ℕ → ColorProbTriple) (x y : ℝ),
      Tendsto f atTop atTop → 0 < x → 0 ≤ y → x+y = 1 →
      Tendsto (fun i => (p i).val 0) atTop (𝓝 x) →
      Tendsto (fun i => (p i).val 1) atTop (𝓝 y) →
      Tendsto (fun i => (p i).val 2) atTop (𝓝 0) →
      Tendsto (fun i => intensity (f i) (p i)) atTop (𝓝 (a:ℝ)) →
      Tendsto (fun i => phase (f i) (p i)) atTop (𝓝 (turn b)) →
      Tendsto (fun i => lawScaledTransient (f i) (p i)) atTop (𝓝 (lawStepSpike a b)))
    {f : ℕ → ℕ} {p : ℕ → ColorProbTriple} (hf : Tendsto f atTop atTop)
    (hi : Tendsto (fun i => intensity (f i) (p i)) atTop (𝓝 (a:ℝ)))
    (hp : Tendsto (fun i => phase (f i) (p i)) atTop (𝓝 (turn b))) :
    Tendsto (fun i => lawScaledTransient (f i) (p i)) atTop (𝓝 (lawStepSpike a b)) := by
  apply tendsto_of_subseq_tendsto
  intro g hg
  obtain ⟨x,k,hk,hx,hs,ht⟩ := extract_colors (p ∘ g)
  let u := g ∘ k
  have hu : Tendsto u atTop atTop := hg.comp hk.tendsto_atTop
  have hn := hf.comp hu
  have hz : ¬ (0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2) := by
    rintro ⟨h₀,h₁,h₂⟩
    exact not_tendsto_atTop_of_tendsto_nhds (hi.comp hu)
      ((((tendsto_natCast_atTop_atTop.comp hn).atTop_mul_pos h₀ (ht 0)).atTop_mul_pos
        h₁ (ht 1)).atTop_mul_pos h₂ (ht 2))
  obtain ⟨r,hr,he,hxy⟩ := align_color x hx hs hz
  let q : ℕ → ColorProbTriple := fun i =>
    ⟨fun j => (p (u i)).val (j+r),fun j => (p _).property.1 _,
      (Equiv.sum_comp (Equiv.addRight r) (p (u i)).val).trans (p _).property.2⟩
  have ht₂ := ht (2+r)
  rw [he] at ht₂
  have hI (i) : intensity (f (u i)) (q i) = intensity (f (u i)) (p (u i)) := by
    have aux (v : ColorProbTriple) : intensity (f (u i)) v = f (u i) * ∏ j, v.val j := by
      rw [Fin.prod_univ_three,intensity]; ring
    rw [aux,aux]
    exact congrArg ((f (u i):ℝ) * ·) (Equiv.prod_comp (Equiv.addRight r) (p (u i)).val)
  have hP (i) : phase (f (u i)) (q i) = phase (f (u i)) (p (u i)) := by
    have h (j) : spike (f (u i)) (q i) j = spike (f (u i)) (p (u i)) (j+r) := by
      simp only [spike,q,add_right_comm j (1 : Fin 3) r]
    simp only [phase,h]
    exact congrArg (fun y : ℝ => Complex.exp (↑(2 * Real.pi * y) * Complex.I))
      (Equiv.sum_comp (Equiv.addRight r) (fun j =>
        spike (f (u i)) (p (u i)) j / (1 + spike (f (u i)) (p (u i)) j)))
  refine ⟨k,(aligned (f ∘ u) q _ _ hn hr (hx (1+r)) hxy (ht _) (ht _) ht₂
    ((hi.comp hu).congr fun i => (hI i).symm)
    ((hp.comp hu).congr fun i => (hP i).symm)).congr' ?_⟩
  filter_upwards [hn.eventually (eventually_ge_atTop 3)] with i h
  exact law_relabel (p (u i)) (q i) _ h r (fun _ => rfl)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
