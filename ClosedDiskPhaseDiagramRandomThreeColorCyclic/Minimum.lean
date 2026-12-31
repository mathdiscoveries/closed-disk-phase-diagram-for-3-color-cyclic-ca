/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.LeastColor

/-! # Minimum counts and the positive real radius -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

/-- At finite winding scale, diverging minimum count forces a unique dominant
color along any subsequence with converging, cyclically aligned densities. -/
theorem minimum_phase {p : ℕ → ColorProbTriple} {a : ℝ}
    (ha : Tendsto (fun n => intensity n (p n)) atTop (𝓝 a))
    (hm : Tendsto (fun n => minCount n (p n)) atTop atTop) :
    Tendsto (fun n => phase n (p n)) atTop (𝓝 1) := by
  choose q hq h using fun n => least_last (p n)
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨x,g,hg,hx,hs,ht⟩ := extract_colors (q ∘ f)
  let k := f ∘ g
  have hk : Tendsto k atTop atTop := hf.comp hg.tendsto_atTop
  have hi : Tendsto (fun i => intensity (k i) (q (k i))) atTop (𝓝 a) :=
    (ha.comp hk).congr fun i => (h _ _).1
  have hc : Tendsto (fun i => (k i:ℝ) * (q (k i)).val 2) atTop atTop :=
    (hm.comp hk).congr fun i => (h _ _).2.2
  have hc' (j) : Tendsto (fun i => (k i:ℝ) * (q (k i)).val j) atTop atTop :=
    tendsto_atTop_mono (fun i => mul_le_mul_of_nonneg_left (hq _ _) (Nat.cast_nonneg _)) hc
  have hx' (j) : x 2 ≤ x j :=
    le_of_tendsto_of_tendsto (ht 2) (ht j) (Eventually.of_forall (fun i => hq _ _))
  have he : x 0 = 0 ∨ x 1 = 0 := by
    by_contra! hn
    have hpos := mul_pos ((hx 0).lt_of_ne hn.1.symm) ((hx 1).lt_of_ne hn.2.symm)
    have hdiv : Tendsto (fun i => intensity (k i) (q (k i))) atTop atTop := by
      apply (hc.atTop_mul_pos hpos ((ht 0).mul (ht 1))).congr
      intro i
      simp only [Function.comp_apply,k,intensity]
      ring
    exact (not_tendsto_atTop_of_tendsto_nhds hi) hdiv
  refine ⟨g,?_⟩
  suffices hlim : Tendsto (fun i => phase (k i) (q (k i))) atTop (𝓝 1) from
    hlim.congr (fun i => (h _ _).2.1.symm)
  rcases he with h₀|h₁
  · have h₂ := le_antisymm ((hx' 0).trans_eq h₀) (hx 2)
    have h₁ : x 1 = 1 := by linarith
    have ht₁ := ht 1
    have ht₂ := ht 2
    rw [h₁] at ht₁
    rw [h₂] at ht₂
    exact dominant_phase 1 hi ht₁ ht₂ (hc' _)
  have h₂ := le_antisymm ((hx' 1).trans_eq h₁) (hx 2)
  have h₀ : x 0 = 1 := by linarith
  have ht₀ := ht 0
  have ht₁ := ht 1
  rw [h₀] at ht₀
  rw [h₁] at ht₁
  exact dominant_phase 0 hi ht₀ ht₁ (hc' _)

/-- Two positive limiting densities leave a spike rate determined by the rare count. -/
theorem bounded_count_phase {f : ℕ → ℕ} {q : ℕ → ColorProbTriple} {x y c : ℝ}
    (hf : Tendsto f atTop atTop) (hx : 0 < x) (hy : 0 < y) (hc : 0 ≤ c)
    (hu : Tendsto (fun i => (q i).val 0) atTop (𝓝 x))
    (hv : Tendsto (fun i => (q i).val 1) atTop (𝓝 y))
    (hm : Tendsto (fun i => (f i:ℝ) * (q i).val 2) atTop (𝓝 c)) :
    Tendsto (fun i => phase (f i) (q i)) atTop (𝓝 (turn (y^2*c))) := by
  have hn : Tendsto (fun i => (f i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hf
  have hw : Tendsto (fun i => (q i).val 2) atTop (𝓝 0) := by
    apply (hm.div_atTop hn).congr'
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    exact mul_div_cancel_left₀ _ hi.ne'
  have h₀ := (hn.atTop_mul_pos (pow_pos hx 2) (hu.pow 2)).atTop_mul_pos hy hv
  have h₁ : Tendsto (fun i => (f i:ℝ) * (q i).val 1 ^ 2 * (q i).val 2) atTop (𝓝 (y^2*c)) := by
    apply ((hv.pow 2).mul hm).congr
    intro i
    ring
  have h₂ : Tendsto (fun i => (f i:ℝ) * (q i).val 2 ^ 2 * (q i).val 0) atTop (𝓝 0) := by
    have ht := (hm.mul hw).mul hu
    rw [mul_zero,zero_mul] at ht
    apply ht.congr
    intro i
    ring
  have hA : Tendsto (fun i => turn (spike (f i) (q i) 0)) atTop (𝓝 1) :=
    turn_cutoff (fun i => (q i).val (0+1) ≤ 1/2) (turn_diverges.comp h₀) rfl
  have hB : Tendsto (fun i => turn (spike (f i) (q i) 1)) atTop (𝓝 (turn (y^2*c))) := by
    apply (turn_limit (by positivity) h₁).congr'
    filter_upwards [hw.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with i hi
    unfold spike
    rw [ite_eq_left (show (q i).val (1+1) ≤ 1/2 from hi.le)]
    rfl
  have hC : Tendsto (fun i => turn (spike (f i) (q i) 2)) atTop (𝓝 1) :=
    turn_cutoff (fun i => (q i).val (2+1) ≤ 1/2) (turn_limit le_rfl h₂) turn_zero
  simpa only [phase_factor, one_mul, mul_one] using (hA.mul hB).mul hC

/-- Necessity uses positivity of the winding limit to exclude the degenerate boundary. -/
theorem phase_minimum {p : ℕ → ColorProbTriple} {a : ℝ} (ha : 0 < a)
    (hi : Tendsto (fun n => intensity n (p n)) atTop (𝓝 a))
    (hp : Tendsto (fun n => phase n (p n)) atTop (𝓝 1)) :
    Tendsto (fun n => minCount n (p n)) atTop atTop := by
  choose q hq h using fun n => least_last (p n)
  by_contra he
  rw [tendsto_atTop] at he
  simp only [not_forall, not_eventually, not_le] at he
  obtain ⟨d,hd⟩ := he
  have hb : ∃ᶠ n : ℕ in atTop, (n:ℝ) * (q n).val 2 ∈ Set.Icc (0:ℝ) d :=
    hd.mono fun n hn => ⟨mul_nonneg (Nat.cast_nonneg _) ((q n).property.1 _),
      ((h n n).2.2.symm.trans_le hn.le)⟩
  obtain ⟨c,hc,f,hf,hm⟩ := isCompact_Icc.tendsto_subseq' hb
  obtain ⟨x,g,hg,hx,_,ht⟩ := extract_colors (q ∘ f)
  let k := f ∘ g
  have hk : Tendsto k atTop atTop := hf.tendsto_atTop.comp hg.tendsto_atTop
  have hi' : Tendsto (fun i => intensity (k i) (q (k i))) atTop (𝓝 a) :=
    (hi.comp hk).congr fun i => (h _ _).1
  have hm' : Tendsto (fun i => (k i:ℝ) * (q (k i)).val 2) atTop (𝓝 c) :=
    hm.comp hg.tendsto_atTop
  have eq : a = x 0 * x 1 * c := by
    apply tendsto_nhds_unique hi'
    apply (((ht 0).mul (ht 1)).mul hm').congr
    intro i
    simp only [Function.comp_apply,k,intensity]
    ring
  have hn := ha.ne'
  rw [eq,mul_ne_zero_iff,mul_ne_zero_iff] at hn
  have hy := (hx 1).lt_of_ne hn.1.2.symm
  have hc' := hc.1.lt_of_ne hn.2.symm
  have hlim := bounded_count_phase (q := q ∘ k) hk ((hx 0).lt_of_ne hn.1.1.symm)
    hy hc'.le (ht 0) (ht 1) hm'
  have hp' : Tendsto (fun i => phase (k i) (q (k i))) atTop (𝓝 1) :=
    (hp.comp hk).congr fun i => (h _ _).2.1
  have hu : turn (x 1 ^ 2 * c) = 1 := tendsto_nhds_unique hlim hp'
  have pos : 0 < x 1 ^ 2 * c := by positivity
  have hz := turn_injective (a := ⟨_,pos.le⟩) (b := 0) (hu.trans turn_zero.symm)
  exact pos.ne' (congrArg NNReal.toReal hz)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
