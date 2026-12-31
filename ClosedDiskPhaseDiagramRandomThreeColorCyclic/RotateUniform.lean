/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SpacingVolume
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ArcAdd

/-! # Uniform locations after choosing a random origin -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

local notation "U" => (volume.restrict (Set.Ico (0:ℝ) 1))
local notation "rot" => (fun (a y : ℝ) => ite (0 < y-a) (y-a) (1+(y-a)))

theorem translate_interval (a b c : ℝ) :
    (volume.restrict (Set.Ioc a b)).map (c + ·) =
      volume.restrict (Set.Ioc (c+a) (c+b)) := by
  have h : (c + ·) ⁻¹' Set.Ioc (c+a) (c+b) = Set.Ioc a b := by ext; simp
  rw [← h, ← Measure.restrict_map (by fun_prop) measurableSet_Ioc, map_add_left_eq_self]

theorem cut_interval (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    U = volume.restrict (Set.Ioc (0:ℝ) a) + volume.restrict (Set.Ioc a 1) := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Set.Ioc_union_Ioc_eq_Ioc ha hb]

theorem rotate_uniform {a : ℝ} (ha : a ∈ Set.Ico (0:ℝ) 1) :
    MeasurePreserving (rot a) U U := by
  have hm : Measurable (rot a) :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) (by fun_prop)
  refine ⟨hm, ?_⟩
  have h₁ : rot a =ᵐ[volume.restrict (Set.Ioc 0 a)] (1-a + ·) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [ite_eq_right (not_lt.mpr (sub_nonpos.mpr hy.2))]
    ring
  have h₂ : rot a =ᵐ[volume.restrict (Set.Ioc a 1)] (-a + ·) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [ite_eq_left (sub_pos.mpr hy.1)]
    ring
  conv_lhs => rw [cut_interval a ha.1 ha.2.le, Measure.map_add _ _ hm,
    Measure.map_congr h₁, Measure.map_congr h₂, translate_interval, translate_interval, add_comm]
  rw [cut_interval (1-a) (sub_nonneg.mpr ha.2.le) (sub_le_self _ ha.1)]
  simp [sub_eq_add_neg, add_comm]

variable {ι : Type} [Fintype ι]

theorem uniform_pivot [DecidableEq ι] (p : ι) (S : Set ({i : ι // i ≠ p} → ℝ)) (hs : MeasurableSet S) :
    Measure.pi (fun _ : ι => U) {f | (fun i : {i : ι // i ≠ p} => rot (f p) (f i.val)) ∈ S} =
      Measure.pi (fun _ : {i : ι // i ≠ p} => U) S := by
  have := circle_prob
  let A := {i : ι // i ≠ p}
  let B := {i : ι // ¬i ≠ p}
  let q : B := ⟨p,not_not.mpr rfl⟩
  let g := fun z : (A → ℝ) × (B → ℝ) => fun i => rot (z.2 q) (z.1 i)
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro i
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop)
      (by fun_prop)
  have hp := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => U) (fun i => i ≠ p)
  refine (hp.measure_preimage (s := g ⁻¹' S) (hg hs).nullMeasurableSet).trans ?_
  rw [Measure.prod_apply_symm (hg hs)]
  let v := Measure.pi (fun _ : A => U) S
  have he : ∀ᵐ y ∂Measure.pi (fun _ : B => U), y q ∈ Set.Ico (0:ℝ) 1 :=
    (measurePreserving_eval _ q).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ico)
  calc
    _ = ∫⁻ _y : B → ℝ, v ∂Measure.pi (fun _ : B => U) := by
      apply lintegral_congr_ae
      filter_upwards [he] with y hy
      exact (measurePreserving_pi (fun _ : A => U) (fun _ : A => U)
        (f := fun _ => rot (y q)) (fun _ => rotate_uniform hy)).measure_preimage hs.nullMeasurableSet
    _ = _ := by simp [v,A]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
