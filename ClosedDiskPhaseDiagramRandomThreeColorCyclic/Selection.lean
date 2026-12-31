/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Success
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.DeleteLimit

/-! # Finite selections from cyclic words dominate the beta stopping test -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Real Finset

local notation "B" => (fun j : ℕ => betaMeasure (1/2) (((j:ℝ)+1)/2))
local notation "Q" => Measure.infinitePi B
attribute [local instance] beta_prob

theorem selection (U : Set TimePoint) {η : ℝ} (hη : 0 < η)
    (k l : ℕ) (hkl : 0 < k+l) {a b w : ℕ → ℝ} {f : ℕ → ℕ} {A D : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hf : Tendsto f atTop atTop)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 A))
    (hd : Tendsto (fun i => w i * f i) atTop (𝓝 D)) :
    ENNReal.ofReal (coeff k) * Q {v | success U η k l A D v} ≤
    liminf (fun i => ENNReal.ofReal (scale k (f i) *
      pool k (f i) (screen U η (a i) (b i) (w i)))) atTop := by
  induction l generalizing k a b f A D with
  | zero =>
    by_cases he : ∃ v, success U η k 0 A D v
    swap
    · rw [show {v | success U η k 0 A D v} = ∅ from Set.eq_empty_of_forall_notMem (fun v hv => he ⟨v,hv⟩),measure_empty,mul_zero]
      exact bot_le
    obtain ⟨v,hv⟩ := he
    rw [success] at hv
    obtain _|k := k
    · omega
    refine (mul_le_of_le_one_right (bot_le : (0:ℝ≥0∞) ≤ _) prob_le_one).trans
      ((total_lower k hf).trans (liminf_le_liminf ?_))
    filter_upwards [ha.eventually (lt_mem_nhds (show A-η < A by linarith)),
      hb.eventually (gt_mem_nhds (show A < A+η by linarith)),
      hd.eventually (gt_mem_nhds hv.1)] with i hi hi' hii
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_left (pool_mono _ _ ?_) (scale_nonneg _ _)
    intro s hs _ t ht _ ht'
    have hu : t.val ≤ A+η+η := by
      rcases ht' with ht'|⟨d,hd',ht'⟩
      · linarith
      have hh := block_fits hd'
      rw [mem_forests.mp hs] at hh
      have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hh) (hw i)
      linarith
    by_contra hc
    exact (not_lt.mpr (hv.2 t hc)) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  | succ l ih =>
    rw [success_step]
    let N := fun i => (f i+1)/2
    let T := fun i j => ENNReal.ofReal (scale k (f i) / f i * (↑(2*j+1:ℕ):ℝ) *
      ∑ d ∈ bridges j, pool (k+1) (f i-(2*j+1)) (fun s => screen U η (a i) (b i) (w i) (d::s)))
    let q := fun x => Q {v | success U η (k+1) l (max A (D*x)) (D*(1-x)) v}
    have hq : Measurable q := by
      have hm : MeasurableSet {p : ℝ × (ℕ → ℝ) |
          success U η (k+1) l (max A (D*p.1)) (D*(1-p.1)) p.2} :=
        success_meas _ _ _ _ (by fun_prop) (by fun_prop) measurable_snd
      exact measurable_measure_prodMk_left hm
    rw [← one_mul (coeff k)]
    refine le_trans (grid_beta k 1 zero_le_one N (grows hf (by norm_num) (half_mesh hf))
      T q hq ?_) (liminf_le_liminf ?_)
    · intro x hx j hj
      refine delete_limit U η k a b w hw hx hf hj _ ?_
      intro K
      let L := fun i => 2*j i+1
      have ht := odd_mesh hf hj
      obtain ⟨hlt,hr⟩ := remainder hf hx.2 ht
      have hl : Tendsto (fun i => w i * L i) atTop (𝓝 (D*x)) := by
        refine (hd.mul ht).congr' ?_
        filter_upwards [hf.eventually (eventually_gt_atTop 0)] with i hi
        unfold L
        field_simp
      have hd' : Tendsto (fun i => w i * (↑(f i-L i:ℕ):ℝ)) atTop (𝓝 (D*(1-x))) := by
        refine (hd.mul hr).congr' ?_
        filter_upwards [hf.eventually (eventually_gt_atTop 0)] with i hi
        unfold L
        field_simp
      have hw' : Tendsto w atTop (𝓝 0) := by
        refine (hd.div_atTop (tendsto_natCast_atTop_atTop.comp hf)).congr' ?_
        filter_upwards [hf.eventually (eventually_gt_atTop 0)] with i hi
        simp only [Function.comp_apply]
        field_simp
      have hs := hl.sub (hw'.mul_const (4*(K:ℝ)+1))
      rw [zero_mul,sub_zero] at hs
      simp_rw [← mul_sub] at hs
      exact ih (k+1) (by omega) (grows hf (sub_pos.mpr hx.2) hr) (ha.max hs) (hb.max hl) hd'
    filter_upwards [hf.eventually (eventually_gt_atTop 0)] with i hi
    unfold T N
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (div_nonneg (scale_nonneg _ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (sum_nonneg (fun _ _ => pool_nonneg _ _ _)))]
    apply le_of_eq
    congr 1
    simp_rw [mul_assoc (scale k (f i) / _)]
    rw [← mul_sum,← pool_step k hi _ (screen_perm U η (a i) (b i) (w i))]
    field_simp

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
