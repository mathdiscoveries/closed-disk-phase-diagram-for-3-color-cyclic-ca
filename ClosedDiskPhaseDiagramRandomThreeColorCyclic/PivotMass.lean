/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PivotWord
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.OneAtom

/-! # Conditional full-turn mass at fixed Poisson counts -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


local notation "U" => (volume.restrict (Set.Ico (0:ℝ) 1))

theorem survival_set {ι : Type} [Countable ι] (w : ι → ℤ) (s : Finset ι) :
    MeasurableSet {x | survives w s x} := by
  simp only [survives,Set.ofPred_forall,Set.ofPred_or]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.union (MeasurableSet.const _)
  exact measurableSet_lt measurable_const (Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i))
      measurable_const measurable_const)

variable {a c : ℕ}
local notation "K" => ((a,a,c+1) : Counts)

theorem pivot_mass (p : Mark K) (hp : sign K p = 0) :
    Measure.pi (fun _ : Mark K => U)
      {x | ∀ j, j ≠ p → sign K j = -1 ∨ balance K x p j < 0} =
    ENNReal.ofReal (bridgeFactor (a+c) a 0) := by
  let w := fun j : {i // i ≠ p} => sign K j.val
  have hw (j) : w j ≤ 1 := by
    have := sign_cases K j.val
    unfold w
    omega
  rw [← pivot_weight p hp,← survival_uniform w hw (pivot_total p hp).ge,
    ← uniform_pivot p _ (survival_set w _)]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq,pivot_survives p hp,arc,lt_self_iff_false,ite_false,w]

theorem fixed_one_mass :
    (conditionalLaw K).toMeasure {1} =
      ↑(c+1 : ℕ) * ENNReal.ofReal (bridgeFactor (a+c) a 0) := by
  let p : Fin (c+1) → Mark K := fun i => .inr (.inr i)
  have hp (i) : sign K (p i) = 0 := by simp [p,sign]
  let F := fun i => {x : Mark K → ℝ | ∀ j, j ≠ p i →
    sign K j = -1 ∨ balance K x (p i) j < 0}
  let μ := Measure.pi (fun _ : Mark K => U)
  have hd : Set.Pairwise (↑(Finset.univ : Finset (Fin (c+1))))
      (fun i j => AEDisjoint μ (F i) (F j)) := by
    intro i _ j _ h
    change μ (F i ∩ F j) = 0
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [uniform_locations (Mark K)] with x hx
    intro he
    have := full_turn_unique hx.1 hx.2 _ _ (hp i) (hp j) he.1 he.2
    exact h (by simpa [p] using this)
  have hm (i) : MeasurableSet (F i) := by
    have ha (j) : Measurable (fun x => arc K x (p i) j) := by
      simp only [arc,lt_self_iff_false,ite_false]
      exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
        (by fun_prop) (by fun_prop)
    simp only [F,Set.ofPred_forall,Set.ofPred_or]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (MeasurableSet.const _).union (measurableSet_lt ?_ measurable_const)
    exact Finset.measurable_fun_sum _ fun l _ =>
      Measurable.ite (measurableSet_lt (ha l) (ha j)) measurable_const measurable_const
  change μ.map (stepSpikeMax K) {1} = _
  rw [Measure.map_apply (stepSpikeMax_measurable K) (measurableSet_singleton _)]
  trans μ (⋃ i ∈ Finset.univ, F i)
  · apply measure_congr
    filter_upwards [uniform_locations (Mark K)] with x hx
    apply propext
    simp only [Set.mem_preimage,Set.mem_singleton_iff,full_turn_iff hx.1 hx.2,
      Set.mem_iUnion,Finset.mem_univ,exists_prop,true_and]
    constructor
    · rintro ⟨i,hi,h⟩
      rcases i with i|i|i
      · simp [sign] at hi
      · simp [sign] at hi
      · exact ⟨i,h⟩
    · rintro ⟨i,h⟩
      exact ⟨p i,hp i,h⟩
  rw [measure_biUnion_finset₀ hd (fun i _ => (hm i).nullMeasurableSet)]
  simp only [μ,F,pivot_mass _ (hp _),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
