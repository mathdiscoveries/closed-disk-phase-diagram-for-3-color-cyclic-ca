/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.LastMark
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.GapProbability

/-! # Separation in the directed coordinates about a fixed origin -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


local notation "U" => (volume.restrict (Set.Ico (0:ℝ) 1))

theorem flip_uniform : MeasurePreserving (fun x : ℝ => 1-x) U U := by
  refine ⟨by fun_prop,?_⟩
  have h : (fun x : ℝ => 1-x) ⁻¹' Set.Ioc 0 1 = Set.Ico 0 1 := by
    ext x
    simp only [Set.mem_preimage,Set.mem_Ico,Set.mem_Ioc]
    constructor <;> intro <;> constructor <;> linarith
  conv_lhs => rw [← h,← Measure.restrict_map (by fun_prop) measurableSet_Ioc]
  rw [(volume.measurePreserving_sub_left 1).map_eq,Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]

theorem oriented_pivot {k : Counts} (p : Mark k)
    (S : Set ({i // i ≠ p} → ℝ)) (hs : MeasurableSet S) :
    Measure.pi (fun _ : Mark k => U) {x | (fun i : {l // l ≠ p} => arc k x p i.val) ∈ S} =
      Measure.pi (fun _ : {i // i ≠ p} => U) S := by
  by_cases h : k.1 < k.2.1
  · let A := {i // i ≠ p}
    let f := fun y : A → ℝ => fun l => 1-y l
    have hf : MeasurePreserving f (Measure.pi (fun _ : A => U)) (Measure.pi (fun _ : A => U)) :=
      measurePreserving_pi _ _ (f := fun _ => (1-·)) (fun _ => flip_uniform)
    refine Eq.trans ?_ (hf.measure_preimage hs.nullMeasurableSet)
    rw [← uniform_pivot p _ (hf.measurable hs)]
    apply measure_congr
    filter_upwards [uniform_locations (Mark k)] with x hx
    apply propext
    apply iff_of_eq
    apply congrArg (· ∈ S)
    funext i
    have hn := hx.2.ne i.property
    simp only [f,arc,ite_eq_left h]
    split_ifs <;> grind
  rw [← uniform_pivot p S hs]
  simp only [arc,ite_eq_right h]

variable {ι : Type} [Fintype ι]

/-- The labels other than j are away from the cut and from each other. -/
def clearCut (j : ι) (ε : ℝ) (y : ι → ℝ) : Prop :=
  (∀ a, a ≠ j → 2*ε < y a ∧ y a < 1-2*ε) ∧
  ∀ a b, a ≠ j → b ≠ j → a ≠ b → 2*ε < |y a - y b|

theorem clear_measurable (j : ι) (ε : ℝ) : MeasurableSet {y | clearCut j ε y} := by
  simp only [clearCut,Set.ofPred_and,Set.ofPred_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ =>
      (measurableSet_lt measurable_const (measurable_pi_apply a)).inter
        (measurableSet_lt (measurable_pi_apply a) measurable_const)
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (show Measurable (fun y : ι → ℝ => |y a-y b|) by fun_prop)

theorem clear_eventually (j : ι) : ∀ᵐ y ∂Measure.pi (fun _ : ι => U),
    ∀ᶠ ε in 𝓝[>] (0:ℝ), clearCut j ε y := by
  have hg : ∀ᵐ x ∂Measure.pi (fun _ : ι => U), ∀ i, x i ≠ 0 :=
    ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => U) (i := i)).eventually
      (show ∀ᵐ r ∂U, r ≠ 0 by rw [ae_iff]; simp)
  filter_upwards [uniform_locations ι,hg] with y hy h
  have ht : Tendsto (fun ε : ℝ => 2*ε) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := (2:ℝ))).mul hid
  apply Eventually.and
  · refine eventually_all.mpr fun i => ?_
    have hp := (hy.1 i).1.lt_of_ne (h i).symm
    filter_upwards [ht.eventually (gt_mem_nhds hp),
      ht.eventually (gt_mem_nhds (sub_pos.mpr (hy.1 i).2))] with ε h₁ h₂ _
    exact ⟨h₁,lt_sub_comm.mp h₂⟩
  refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
  by_cases hab : a = b
  · exact Eventually.of_forall fun _ _ _ hne => (hne hab).elim
  filter_upwards [ht.eventually (gt_mem_nhds (abs_pos.mpr
    (sub_ne_zero.mpr (hy.2.ne hab))))] with ε he _ _ _
  exact he

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
