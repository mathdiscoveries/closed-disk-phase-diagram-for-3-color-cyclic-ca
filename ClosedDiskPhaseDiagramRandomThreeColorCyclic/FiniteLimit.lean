/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.MarkedLimit
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.LowLimit
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BoundaryLimit

/-! # Forward convergence at every nonzero disk point -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem finite_positive (a b : ℝ≥0) (ha : 0 < a)
    {f : ℕ → ℕ} {p : ℕ → ColorProbTriple} (hf : Tendsto f atTop atTop)
    (hi : Tendsto (fun i => intensity (f i) (p i)) atTop (𝓝 (a:ℝ)))
    (ht : Tendsto (fun i => phase (f i) (p i)) atTop (𝓝 (turn b))) :
    Tendsto (fun i => lawScaledTransient (f i) (p i)) atTop (𝓝 (lawStepSpike a b)) := by
  refine aligned_limit a b ?_ hf hi ht
  intro g q x y hg hx hy hs hu hv hw hi' ht'
  have hpair : Tendsto (fun i => (g i:ℝ)*(q i).val 1*(q i).val 2) atTop (𝓝 ((a:ℝ)/x)) := by
    apply (hi'.div hu hx.ne').congr'
    filter_upwards [hu.eventually_ne hx.ne'] with i h
    simp only [Pi.div_apply,intensity]
    field_simp
  have hc : Tendsto (fun i => (g i:ℝ)*(q i).val 1) atTop atTop := by
    rcases extract_count (fun i => (g i:ℝ)*(q i).val 1)
      (fun i => mul_nonneg (Nat.cast_nonneg _) ((q i).property.1 _)) with h | ⟨c,r,hr,h⟩
    · exact h
    have he : (a:ℝ)/x = (c:ℝ)*0 := tendsto_nhds_unique
      (hpair.comp hr.tendsto_atTop) (h.mul (hw.comp hr.tendsto_atTop))
    rw [mul_zero] at he
    exact ((div_pos (show 0 < (a:ℝ) from ha) hx).ne' he).elim
  have hb : (b:ℝ) = (a:ℝ)/x*y := by
    rcases hy.eq_or_lt with h|h
    · subst y
      rw [add_zero] at hs
      subst x
      have he := dominant_phase 0 hi' hu hv hc
      have h0 : b = 0 := turn_injective ((tendsto_nhds_unique ht' he).trans turn_zero.symm)
      simp [h0]
    have he := bounded_count_phase hg hx h (by positivity) hu hv (third_count hx h hu hv hi')
    let d : ℝ≥0 := ⟨y^2*((a:ℝ)/(x*y)),by positivity⟩
    have h' : b = d := turn_injective (tendsto_nhds_unique ht' he)
    rw [h']
    change y^2*((a:ℝ)/(x*y)) = _
    field_simp
  have hsp : Tendsto (fun i => (g i:ℝ)*((q i).val 1 ^ 2 * (q i).val 2)) atTop (𝓝 (b:ℝ)) := by
    rw [hb]
    exact (hpair.mul hv).congr fun i => by ring
  have hr : Tendsto (fun i => (g i:ℝ)*(q i).val 1*(q i).val 2^2) atTop (𝓝 0) := by
    have h := hpair.mul hw
    rw [mul_zero] at h
    exact h.congr fun i => by ring
  let G (i) := g i - 1 + 1
  have he : g =ᶠ[atTop] G := (hg.eventually (eventually_ge_atTop 1)).mono
    fun _ hi => (Nat.sub_add_cancel hi).symm
  have hG : Tendsto G atTop atTop := hg.congr' he
  refine (marked_limit (p := q) hG a b (hi'.congr' ?_) (hsp.congr' ?_) hw
    (hr.congr' ?_) (hc.congr' ?_)).congr' ?_ <;> filter_upwards [he] with i hi <;> rw [hi]

theorem finite_forward (a b : ℝ≥0) {f : ℕ → ℕ} {p : ℕ → ColorProbTriple}
    (hf : Tendsto f atTop atTop)
    (hi : Tendsto (fun i => intensity (f i) (p i)) atTop (𝓝 (a:ℝ)))
    (ht : Tendsto (fun i => phase (f i) (p i)) atTop (𝓝 (turn b))) :
    Tendsto (fun i => lawScaledTransient (f i) (p i)) atTop (𝓝 (lawStepSpike a b)) := by
  rcases eq_zero_or_pos a with rfl|ha
  · exact low_limit b hf hi ht
  exact finite_positive a b ha hf hi ht

theorem nonzero_forward {z : Disk} (hz : z ≠ 0)
    {f : ℕ → ℕ} {p : ℕ → ColorProbTriple} (hf : Tendsto f atTop atTop)
    (h : Tendsto (fun i => diskInvariant (f i) (p i)) atTop (𝓝 z)) :
    Tendsto (fun i => lawScaledTransient (f i) (p i)) atTop (𝓝 (diskLaw z)) := by
  rw [diskLaw,ite_eq_right hz]
  exact finite_forward _ _ hf (polar_subseq hz h).1 (polar_subseq hz h).2

theorem nonzero_realization (z : Disk) (hz : z ≠ 0) :
    ∃ p : ℕ → ColorProbTriple, (∀ n, (p n).val = realizingWeights z n) ∧
      Tendsto (fun n => diskInvariant n (p n)) atTop (𝓝 z) ∧
      Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 (diskLaw z)) := by
  obtain ⟨p,hp,h⟩ := realize_coordinate z
  exact ⟨p,hp,h,nonzero_forward hz (f := id) tendsto_id h⟩

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
