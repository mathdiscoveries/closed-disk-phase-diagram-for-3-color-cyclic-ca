/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Dominant
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Minimum
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Seam

/-! # Phase and law at zero intensity with color zero of positive density -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


variable {p : ℕ → ColorProbTriple} {f : ℕ → ℕ}

/-- If the expected number of ones stays bounded, the first angular
factor alone survives at the color-zero vertex. -/
theorem low_phase {c : ℝ≥0}
    (h₀ : Tendsto (fun i => (p i).val 0) atTop (𝓝 1))
    (h₁ : Tendsto (fun i => (p i).val 1) atTop (𝓝 0))
    (h₂ : Tendsto (fun i => (p i).val 2) atTop (𝓝 0))
    (hc : Tendsto (fun i => (f i:ℝ)*(p i).val 1) atTop (𝓝 (c:ℝ))) :
    Tendsto (fun i => phase (f i) (p i)) atTop (𝓝 (turn c)) := by
  have ha : Tendsto (fun i => (f i:ℝ)*(p i).val 0 ^ 2*(p i).val 1) atTop (𝓝 (c:ℝ)) := by
    simpa only [one_pow,mul_one,mul_left_comm,mul_comm,mul_assoc] using (h₀.pow 2).mul hc
  have hb : Tendsto (fun i => (f i:ℝ)*(p i).val 1 ^ 2*(p i).val 2) atTop (𝓝 0) := by
    have ht := (hc.mul h₁).mul h₂
    rw [mul_zero] at ht
    apply ht.congr
    intro i
    ring
  have hA : Tendsto (fun i => turn (spike (f i) (p i) 0)) atTop (𝓝 (turn c)) := by
    apply (turn_limit c.coe_nonneg ha).congr'
    filter_upwards [h₁.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with i hi
    unfold spike
    rw [ite_eq_left (show (p i).val (0+1) ≤ 1/2 from hi.le)]
    rfl
  have hB : Tendsto (fun i => turn (spike (f i) (p i) 1)) atTop (𝓝 1) :=
    turn_cutoff (fun i => (p i).val (1+1) ≤ 1/2) (turn_limit le_rfl hb) turn_zero
  have hC : Tendsto (fun i => turn (spike (f i) (p i) 2)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h₀.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with i hi
    unfold spike
    rw [ite_eq_right (show ¬ (p i).val (2+1) ≤ 1/2 from not_le.mpr hi),turn_zero]
  simpa only [phase_factor,mul_one] using (hA.mul hB).mul hC

/-- Extract either a diverging count or a finite limiting mean. -/
theorem extract_count (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) :
    Tendsto u atTop atTop ∨ ∃ (c : ℝ≥0) (g : ℕ → ℕ), StrictMono g ∧
      Tendsto (u ∘ g) atTop (𝓝 (c:ℝ)) := by
  by_cases he : Tendsto u atTop atTop
  · exact Or.inl he
  rw [tendsto_atTop] at he
  simp only [not_forall,not_eventually,not_le] at he
  obtain ⟨d,hd⟩ := he
  have hb : ∃ᶠ n in atTop, u n ∈ Set.Icc (0:ℝ) d :=
    hd.mono fun n hn => ⟨hu n,hn.le⟩
  obtain ⟨c,hc,g,hg,hm⟩ := isCompact_Icc.tendsto_subseq' hb
  exact Or.inr ⟨⟨c,hc.1⟩,g,hg,hm⟩

theorem low_vertex {b : ℝ≥0} (hf : Tendsto f atTop atTop)
    (h₀ : Tendsto (fun i => (p i).val 0) atTop (𝓝 1))
    (h₁ : Tendsto (fun i => (p i).val 1) atTop (𝓝 0))
    (h₂ : Tendsto (fun i => (p i).val 2) atTop (𝓝 0))
    (hi : Tendsto (fun i => intensity (f i) (p i)) atTop (𝓝 0))
    (hp : Tendsto (fun i => phase (f i) (p i)) atTop (𝓝 (turn b))) :
    Tendsto (fun i => lawScaledTransient (f i) (p i)) atTop (𝓝 (lawStepSpike 0 b)) := by
  have hpair : Tendsto (fun i => (f i:ℝ)*(p i).val 1*(p i).val 2) atTop (𝓝 0) := by
    have h := hi.div h₀ one_ne_zero
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [h₀.eventually_ne one_ne_zero] with i hh
    simp only [Pi.div_apply,intensity]
    field_simp
  have hd := (tendsto_natCast_atTop_atTop.comp hf).atTop_mul_pos zero_lt_one h₀
  apply tendsto_of_subseq_tendsto
  intro g hg
  rcases extract_count (fun i => (f (g i):ℝ)*(p (g i)).val 1)
      (fun i => mul_nonneg (Nat.cast_nonneg _) ((p _).property.1 _)) with hm|⟨c,k,hk,hm⟩
  · have he := dominant_phase (p := p ∘ g) (f := f ∘ g) 0 (hi.comp hg)
      (h₀.comp hg) (h₁.comp hg) hm
    have hb : b = 0 := turn_injective ((tendsto_nhds_unique (hp.comp hg) he).trans turn_zero.symm)
    rw [hb]
    exact ⟨id,quiet_dense (p := p ∘ g) (hf.comp hg) (hpair.comp hg) hm⟩
  have ht := hg.comp hk.tendsto_atTop
  have he := low_phase (c := c) (p := p ∘ (g ∘ k)) (f := f ∘ (g ∘ k))
    (h₀.comp ht) (h₁.comp ht) (h₂.comp ht) hm
  have hb : b = c := turn_injective (tendsto_nhds_unique (hp.comp ht) he)
  rw [hb]
  exact ⟨k,quiet_rare (p := p ∘ (g ∘ k)) (hf.comp ht) (hpair.comp ht) (hd.comp ht) c hm⟩

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
