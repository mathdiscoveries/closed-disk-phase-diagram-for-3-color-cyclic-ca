/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Moments
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Conditional moments for the independent path before closing the ring -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


variable {n : ℕ} (p : ColorProbTriple)

theorem color_integral (j : Fin n) (f : Fin 3 → ℝ) :
    ∫ x, f (x j) ∂(iidColors n p).toMeasure = ∑ a, p.val a * f a := by
  let ν := (PMF.ofFintype (fun i => ENNReal.ofReal (p.val i)) (color_sum p)).toMeasure
  have he : (iidColors n p).toMeasure.map (fun x => x j) = ν :=
    (measurePreserving_eval (fun _ : Fin n => ν) j).map_eq
  rw [← integral_map (measurable_pi_apply j).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable,he, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [measureReal_def,ν,ENNReal.toReal_ofReal (p.property.1 a)]

/-- The sigma algebra of all observations up to and including index i. -/
@[instance_reducible] def observed (i : Fin n) : MeasurableSpace (Fin n → Fin 3) :=
  ⨆ k ∈ Set.Iic i, MeasurableSpace.comap (fun x : Fin n → Fin 3 => x k) inferInstance

theorem observed_le (i : Fin n) : observed i ≤ (inferInstance : MeasurableSpace (Fin n → Fin 3)) :=
  iSup_le fun k => iSup_le fun _ => (measurable_pi_apply k).comap_le

theorem observed_eval {i k : Fin n} (hk : k ≤ i) :
    Measurable[observed i] (fun x : Fin n → Fin 3 => x k) :=
  Measurable.of_comap_le (le_iSup₂_of_le k (Set.mem_Iic.mpr hk) le_rfl)

/-- Independence removes the future coordinate from the conditional expectation. -/
theorem future_color {i j : Fin n} (hij : i < j) (f : Fin 3 → ℝ) :
    (iidColors n p).toMeasure[fun x => f (x j) | observed i] =ᵐ[(iidColors n p).toMeasure]
      fun _ => ∑ a, p.val a * f a := by
  let ν := (PMF.ofFintype (fun i => ENNReal.ofReal (p.val i)) (color_sum p)).toMeasure
  have hi : iIndepFun (fun k : Fin n => fun x : Fin n → Fin 3 => x k)
      (iidColors n p).toMeasure :=
    iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ => id)
      (fun _ => measurable_id.aemeasurable)
  let M := fun k : Fin n => MeasurableSpace.comap (fun x : Fin n → Fin 3 => x k) inferInstance
  have hm (k) : M k ≤ (inferInstance : MeasurableSpace (Fin n → Fin 3)) := (measurable_pi_apply k).comap_le
  have hind : Indep (M j) (observed i) (iidColors n p).toMeasure := by
    have hd : Disjoint ({j} : Set (Fin n)) (Set.Iic i) := by simp [hij.not_ge]
    have h := indep_iSup_of_disjoint hm hi hd
    rw [iSup_singleton] at h
    exact h
  rw [← color_integral p j f]
  exact condExp_indep_eq (hm j) (observed_le i)
    ((measurable_of_finite f).comp (comap_measurable (fun x : Fin n → Fin 3 => x j))).stronglyMeasurable hind

/-- Freeze the observed color by partitioning the sample space into its three fibers. -/
theorem conditional_row {i j : Fin n} (hij : i < j) (f : Fin 3 → Fin 3 → ℝ) :
    (iidColors n p).toMeasure[fun x => f (x i) (x j) | observed i] =ᵐ[(iidColors n p).toMeasure]
      fun x => ∑ b, p.val b * f (x i) b := by
  let μ := (iidColors n p).toMeasure
  let S := fun a : Fin 3 => {x : Fin n → Fin 3 | x i = a}
  let g := fun a : Fin 3 => fun x : Fin n → Fin 3 => f a (x j)
  have hs (a) : MeasurableSet[observed i] (S a) :=
    observed_eval (le_refl i) (measurableSet_singleton a)
  have he : (fun x : Fin n → Fin 3 => f (x i) (x j)) = ∑ a, (S a).indicator (g a) := by
    ext x
    simp [Finset.sum_apply,S,g,Set.indicator,eq_comm]
  rw [he]
  refine (condExp_finsetSum (fun _ _ => Integrable.of_finite) _).trans ?_
  have h (a : Fin 3) :
      μ[(S a).indicator (g a) | observed i] =ᵐ[μ]
        (S a).indicator (fun _ => ∑ b, p.val b * f a b) := by
    refine (condExp_indicator Integrable.of_finite (hs a)).trans ?_
    filter_upwards [future_color p hij (f a)] with x hx
    simp only [Set.indicator]
    split_ifs
    · exact hx
    · rfl
  filter_upwards [ae_all_iff.mpr h] with x hx
  change (∑ a, μ[(S a).indicator (g a) | observed i]) x = _
  simp only [Finset.sum_apply,hx]
  simp [Set.indicator,S,eq_comm]

/-- Lemma 3.1 of the earlier written proof (sources/proof.md)
with the last independent coordinate included. The conditional
mean vanishes, so the conditional second moment is also the variance. -/
theorem martingale_increment (i : Fin n) :
    let μ := (iidColors (n+1) p).toMeasure
    let d := fun x : Fin (n+1) → Fin 3 => fluctuation p (x i.castSucc) (x i.succ)
    StronglyMeasurable[observed i.succ] d ∧ Integrable d μ ∧
    (∀ x, |d x| ≤ 3) ∧
    (μ[d | observed i.castSucc] =ᵐ[μ] fun _ => 0) ∧
    (μ[fun x => (d x)^2 | observed i.castSucc] =ᵐ[μ]
      fun x => localVariance p (x i.castSucc)) ∧
    (∫ x, localVariance p (x i.castSucc) ∂μ) = 18*p.val 0*p.val 1*p.val 2 ∧
    (∫ x, (localVariance p (x i.castSucc))^2 ∂μ) ≤ 27*p.val 0*p.val 1*p.val 2 := by
  intro μ d
  have h : i.castSucc < i.succ := Fin.castSucc_lt_succ
  refine ⟨?_,Integrable.of_finite,fun _ => fluctuation_bound _ _ _,?_,?_,?_,?_⟩
  · exact ((measurable_of_finite (Function.uncurry (fluctuation p))).comp
      ((observed_eval h.le).prodMk (observed_eval (le_refl _)))).stronglyMeasurable
  · exact (conditional_row p h (fluctuation p)).trans
      (ae_of_all _ fun x => (row_moments p (x i.castSucc)).1)
  · exact (conditional_row p h (fun a b => (fluctuation p a b)^2)).trans
      (ae_of_all _ fun x => (row_moments p (x i.castSucc)).2)
  · exact (color_integral p i.castSucc (localVariance p)).trans (variance_moments p).1
  · exact (color_integral p i.castSucc (fun a => (localVariance p a)^2)).trans_le
      (variance_moments p).2

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
