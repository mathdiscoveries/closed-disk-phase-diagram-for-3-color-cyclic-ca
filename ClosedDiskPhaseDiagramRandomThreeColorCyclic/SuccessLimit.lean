/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Selection

/-! # The stopping test eventually accepts almost every interior outcome -/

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

local notation "R" => (fun (n : ℕ) (v : ℕ → ℝ) => ∏ i ∈ Finset.range n, (1 - v i))
local notation "F" => (fun (n : ℕ) (v : ℕ → ℝ) => v n * R n v)

theorem residue_small :
    ∀ᵐ v ∂Q, ∀ x : ℝ, 0 < x → ∀ᶠ n : ℕ in atTop, R n v < x := by
  let g := fun v => ⨅ n : ℕ, ENNReal.ofReal (R n v)
  have hm : Measurable g := Measurable.iInf (fun n => by fun_prop)
  have hg : (∫⁻ v, g v ∂Q) = 0 := by
    apply le_antisymm _ bot_le
    have ht := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rw [ENNReal.ofReal_zero] at ht
    refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
    rw [← residue_mean,ofReal_integral_eq_lintegral_ofReal (residue_integrable _ _)
      (by filter_upwards [stick_open] with v hv; simpa using (residue_bounds hv n).1.le)]
    simp only [pow_one]
    exact lintegral_mono fun v => iInf_le _ n
  filter_upwards [(lintegral_eq_zero_iff hm).mp hg,stick_open] with v hv ho
  intro x hx
  have ht : (⨅ n : ℕ, ENNReal.ofReal (R n v)) < ENNReal.ofReal x :=
    (show g v = 0 from hv).trans_lt (ENNReal.ofReal_pos.mpr hx)
  obtain ⟨n,hn⟩ := iInf_lt_iff.mp ht
  have ha : Antitone (fun j : ℕ => R j v) := by
    refine antitone_nat_of_succ_le fun j => ?_
    dsimp only
    rw [prod_range_succ]
    exact mul_le_of_le_one_right (residue_bounds ho j).1.le (sub_le_self _ (ho j).1.le)
  exact (eventually_ge_atTop n).mono fun j hj => (ha hj).trans_lt
    (lt_of_not_ge fun hh => hn.not_ge (ENNReal.ofReal_le_ofReal hh))

theorem inspect (U : Set TimePoint) (η : ℝ) (v : ℕ → ℝ) (k l : ℕ) (a : ℝ) :
    success U η k l a (R k v) v ↔
    ∃ b, (∀ x, b ≤ x ↔ a ≤ x ∧ ∀ j, k ≤ j → j < k+l → F j v ≤ x) ∧
      success U η (k+l) 0 b (R (k+l) v) v := by
  induction l generalizing a k with
  | zero =>
    refine ⟨fun h => ⟨a,fun x => by simp; omega,h⟩,?_⟩
    rintro ⟨b,hb,h⟩
    have he : b = a := le_antisymm ((hb a).mpr ⟨le_rfl,by intros; omega⟩)
      ((hb b).mp le_rfl).1
    rwa [he] at h
  | succ l ih =>
    rw [success,← prod_range_succ,ih,show k+1+l=k+(l+1) by omega]
    apply exists_congr
    intro b
    apply and_congr_left'
    apply forall_congr'
    intro x
    rw [max_le_iff,mul_comm _ (v k)]
    apply iff_congr Iff.rfl
    constructor
    · rintro ⟨⟨h,h'⟩,hh⟩
      refine ⟨h,fun j hj hl => ?_⟩
      obtain rfl|hjk := hj.eq_or_lt
      · exact h'
      exact hh j hjk hl
    rintro ⟨h,hh⟩
    exact ⟨⟨h,hh k le_rfl (by omega)⟩,fun j hj hl => hh j (by omega) hl⟩

theorem success_eventual (U : Set TimePoint) (hU : IsOpen U) :
    ∀ᵐ v ∂Q, largestPiece v ∈ U →
      ∀ᶠ n : ℕ in atTop, success U (1/((n:ℝ)+1)) 0 n 0 1 v := by
  filter_upwards [residue_small,stick_open] with v hs hv
  intro hu
  obtain ⟨hm,j,hj⟩ := stick_attained v hv
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU _ hu
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4:ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε),hs _ hm.1,eventually_gt_atTop j]
    with n hn hr hjn
  have h := inspect U (1/((n:ℝ)+1)) v 0 n 0
  simp only [zero_add,range_zero,prod_empty] at h
  refine h.mpr ⟨(largestPiece v).val,fun x => ?_,?_⟩
  · constructor
    · intro hx
      refine ⟨hm.1.le.trans hx, fun i _ _ => le_trans ?_ hx⟩
      have hi := fragment_bounds hv i
      have hb := le_iSup (fun k => Set.projIcc 0 1 time_order (F k v)) i
      rw [Set.projIcc_of_mem _ (show F i v ∈ Set.Icc (0:ℝ) 1 from ⟨hi.1.le,hi.2.le⟩)] at hb
      exact hb
    intro hx
    rw [hj]
    exact hx.2 j (Nat.zero_le _) hjn
  rw [success]
  refine ⟨hr.trans (lt_add_of_pos_right _ (by positivity)),fun t ht' => ?_⟩
  by_contra! hlt
  apply ht'
  apply hball
  rw [Metric.mem_ball,dist_comm,Subtype.dist_eq,Real.dist_eq]
  exact hlt.trans hn

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
