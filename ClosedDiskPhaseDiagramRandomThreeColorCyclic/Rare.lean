/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.RareWeights
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Chiral
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SpikeLimits

/-! # Weak limits on the binary faces of the probability simplex -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem varying_rare_count_liminf (c : ℝ≥0) (a : Fin 3) (ha : a ≠ 0) (p : ℕ → ColorProbTriple)
 (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (hp : ∀ n, (p n).val 0 = 1 - (p n).val a)
    (hc : Tendsto (fun n => (↑(f n + 1) : ℝ) * (p n).val a) atTop (𝓝 (c:ℝ)))
    (m : ℕ) {S : Set TimePoint} (hS : IsOpen S) :
    (poissonMeasure c) {m} *
      (if a = 1 then (conditionalLaw (0,0,m)).toMeasure S else (Measure.dirac 0) S) ≤
      liminf (fun n : ℕ => (iidColors (f n+1) (p n)).toMeasure
        {x | scaled x ∈ S ∧ (Finset.univ.filter fun j => x j = a).card = m}) atTop := by
  let T := fun n : ℕ => Finset.univ.filter fun u : Mark (0,0,m) → Fin (n+1) =>
    Function.Injective u ∧ scaled (paint a u) ∈ S
  have hb := paint_open_limit a ha m hS T (fun _ _ hi hs =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hs⟩)
  have hu (i) : (p i).val a ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(p i).property.1 _,sub_nonneg.mp ((hp i) ▸ (p i).property.1 0 : 0 ≤ 1 - (p i).val a)⟩
  have ht := varying_weight ((tendsto_add_atTop_nat 1).comp hf) hu hc m
  rw [← ht.liminf_eq]
  refine (mul_le_mul_right (hb.trans (liminf_le_liminf_of_le hf)) _).trans
    (ENNReal.le_liminf_mul.trans ?_)
  refine liminf_le_liminf (.of_forall fun i => ?_)
  let v : ℝ≥0 := ⟨(↑(f i + 1) : ℝ) * (p i).val a, mul_nonneg (Nat.cast_nonneg _) (hu i).1⟩
  have hv : (v:ℝ)/(f i+1:ℕ) = (p i).val a := mul_div_cancel_left₀ _ (by positivity)
  have hl := paint_lower ha v ((hp i).trans (congrArg (1 - ·) hv.symm)) hv.symm S
    (T (f i)) (fun _ h => (Finset.mem_filter.mp h).2)
  rw [hv] at hl
  exact hl

theorem varying_rare_limit (c : ℝ≥0) (a : Fin 3) (ha : a ≠ 0) (p : ℕ → ColorProbTriple)
 (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (hp : ∀ n, (p n).val 0 = 1 - (p n).val a)
    (hc : Tendsto (fun n => (↑(f n + 1) : ℝ) * (p n).val a) atTop (𝓝 (c:ℝ))) :
    Tendsto (fun n => lawScaledTransient (f n+1) (p n)) atTop
      (𝓝 (if a = 1 then lawStepSpike 0 c else ⟨Measure.dirac 0,zero_dirac_prob⟩)) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro S hS
  let D := fun m : ℕ => if a = 1 then (conditionalLaw (0,0,m)).toMeasure S else
    (Measure.dirac (0 : TimePoint)) S
  let E := fun n m : ℕ => {x : Fin (f n+1) → Fin 3 |
    scaled x ∈ S ∧ (Finset.univ.filter fun j => x j = a).card = m}
  let g := fun n m => (iidColors (f n+1) (p n)).toMeasure (E n m)
  have he : (if a = 1 then lawStepSpike 0 c else
      (⟨Measure.dirac 0,zero_dirac_prob⟩ : Law)).toMeasure S = ∫⁻ m, D m ∂poissonMeasure c := by
    by_cases h : a = 1
    · simp only [D,h,↓reduceIte,mixture_nested _ _ hS.measurableSet,
        zero_poisson,lintegral_dirac]
    simp [D,h]
  have heq (n : ℕ) : (lawScaledTransient (f n+1) (p n)).toMeasure S =
      ∫⁻ m, g n m ∂Measure.count := by
    rw [lintegral_count]
    have hd : Pairwise (Function.onFun Disjoint (E n)) := by
      intro i j hij
      exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.2.symm.trans hj.2)
    have hm (m) : MeasurableSet (E n m) := (Set.toFinite _).measurableSet
    have hu : scaled ⁻¹' S = ⋃ m, E n m := by
      ext x
      simp [E]
    change ((iidColors (f n+1) (p n)).toMeasure.map scaled) S = _
    rw [Measure.map_apply (measurable_of_finite _) hS.measurableSet,hu,measure_iUnion hd hm]
  simp only [he,heq]
  rw [lintegral_countable',← lintegral_count]
  refine le_trans (lintegral_mono ?_) (lintegral_liminf_le (fun _ => measurable_of_countable _))
  intro m
  change D m * (poissonMeasure c) {m} ≤ _
  rw [mul_comm]
  exact varying_rare_count_liminf c a ha p f hf hp hc m hS



theorem rare_limit (c : ℝ≥0) (a : Fin 3) (ha : a ≠ 0) (p : ℕ → ColorProbTriple)
    (hp : ∀ᶠ n in atTop, (p n).val 0 = 1 - (c:ℝ)/n ∧ (p n).val a = (c:ℝ)/n) :
    Tendsto (fun n => lawScaledTransient n (p n)) atTop
      (𝓝 (if a = 1 then lawStepSpike 0 c else ⟨Measure.dirac 0,zero_dirac_prob⟩)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  let v (n : ℕ) : ColorProbTriple := if (p (n+1)).val 0 = 1 - (p (n+1)).val a then p (n+1)
    else ⟨![1,0,0],prob_vec zero_le_one le_rfl le_rfl (by norm_num)⟩
  have hv (n) : (v n).val 0 = 1 - (v n).val a := by
    unfold v
    split
    · assumption
    fin_cases a <;> simp at ha ⊢
  have he : ∀ᶠ n in atTop, v n = p (n+1) ∧ (p (n+1)).val a = (c:ℝ)/(n+1:ℕ) := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hp] with n hn
    exact ⟨ite_eq_left (hn.1.trans (congrArg (1 - ·) hn.2.symm)), hn.2⟩
  have hc : Tendsto (fun n : ℕ => (↑(n+1):ℝ) * (v n).val a) atTop (𝓝 (c:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    rw [hn.1,hn.2,mul_div_cancel₀ _ (by positivity)]
  apply (varying_rare_limit c a ha v id tendsto_id hv hc).congr'
  filter_upwards [he] with n hn
  rw [hn.1]
  rfl

/-- The paper's proposition "Chiral zero-winding pair".
The two chiral triples give different limits despite
identically vanishing winding parameter and minimum count on the stated range. -/
theorem chiral_pair (c : ℝ≥0) (hc : 0 < c) :
    let δ : Law := ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
    ∃ p q : ℕ → ColorProbTriple,
      (∀ n : ℕ, max 3 ⌈(c : ℝ)⌉₊ ≤ n →
        (p n).val = ![1-(c : ℝ)/n, 0, (c : ℝ)/n] ∧
        (q n).val = ![1-(c : ℝ)/n, (c : ℝ)/n, 0] ∧
        intensity n (p n) = 0 ∧ intensity n (q n) = 0 ∧
        minCount n (p n) = 0 ∧ minCount n (q n) = 0) ∧
      Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 δ) ∧
      Tendsto (fun n => lawScaledTransient n (q n)) atTop (𝓝 (lawStepSpike 0 c)) ∧
      lawStepSpike 0 c ≠ δ := by
  obtain ⟨p,q,h,_,_,hne⟩ := chiral_coordinates c hc
  refine ⟨p,q,h,?_,?_,hne⟩
  · refine rare_limit c 2 (by decide) p ?_
    filter_upwards [eventually_ge_atTop (max 3 ⌈(c : ℝ)⌉₊)] with n hn
    rw [(h n hn).1]
    exact ⟨rfl,rfl⟩
  · refine rare_limit c 1 one_ne_zero q ?_
    filter_upwards [eventually_ge_atTop (max 3 ⌈(c : ℝ)⌉₊)] with n hn
    rw [(h n hn).2.1]
    exact ⟨rfl,rfl⟩

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
