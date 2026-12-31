/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PlacementCount
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PaintCount

/-! # A lower bound for an event covered by separated placements -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


open Fin.CommRing
variable {n : ℕ} [NeZero n] {k : Counts}

theorem placement_sum (p : ColorProbTriple) (T : Finset (Mark k → Fin n))
    (B : Set (Fin n → Fin 3))
    (hi : ∀ u ∈ T, Function.Injective u)
    (hw : ∀ u ∈ T, Function.Injective (Function.uncurry (window ∘ u)))
    (hb : ∀ u ∈ T, ∀ x : Fin n → Fin 3, (∀ j, marked x j ↔ ∃ i, u i = j) →
      (∀ i, jump x (u i) = label k i) → x ∈ B) :
    (T.card:ℝ) * (((p.val 0 * p.val 1 * p.val 2)^(k.1+k.2.1) * ((p.val 1)^2 * p.val 2)^k.2.2) *
      ((iidColors n p).toMeasure.real {x | ∀ i, ¬ marked x i} -
        Fintype.card (Mark k) * (p.val 2 + p.val 2))) ≤
    ((k.1.factorial * (k.2.1.factorial * k.2.2.factorial) : ℕ):ℝ) * (iidColors n p).toMeasure.real {x | x ∈ B ∧ markedCounts x = k} := by
  let μ := (iidColors n p).toMeasure
  let E (u : Mark k → Fin n) := {x : Fin n → Fin 3 | (∀ j, marked x j ↔ ∃ i, u i = j) ∧
    ∀ i, jump x (u i) = label k i}
  let F := {x | x ∈ B ∧ markedCounts x = k}
  let I (A : Set (Fin n → Fin 3)) := A.indicator fun _ => (1:ℝ)
  have he (A) : μ.real A = ∫ x, I A x ∂μ := by
    unfold I
    rw [integral_indicator (Set.toFinite A).measurableSet,
      setIntegral_const,smul_eq_mul,mul_one]
  have h : ∑ u ∈ T, μ.real (E u) ≤ ((k.1.factorial * (k.2.1.factorial * k.2.2.factorial) : ℕ):ℝ) * μ.real F := by
    simp_rw [he]
    rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite),← integral_const_mul]
    refine integral_mono Integrable.of_finite Integrable.of_finite (fun x => ?_)
    let P := T.filter (fun u => x ∈ E u)
    have he' : ∑ u ∈ T, I (E u) x = (P.card:ℝ) := by
      simp [I,Set.indicator,P]
      congr 1
      ext u
      simp
    rw [he']
    rcases P.eq_empty_or_nonempty with h|⟨u,hu⟩
    · rw [h]
      simp [I,Set.indicator]
      split <;> positivity
    have hP := Finset.mem_filter.mp hu
    have hF : x ∈ F := ⟨hb u hP.1 x hP.2.1 hP.2.2,
      placement_counts u (hi u hP.1) x hP.2.1 hP.2.2⟩
    rw [show I F x = 1 from Set.indicator_of_mem hF _,mul_one]
    exact Nat.cast_le.mpr <| placement_multiplicity x P
      (fun u hu => hi u (Finset.mem_filter.mp hu).1)
      (fun _ hu => (Finset.mem_filter.mp hu).2)
  apply le_trans _ h
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun u hu => placement_lower p (hw u hu)

theorem placement_bound (p : ColorProbTriple) (T : Finset (Mark k → Fin n))
    (B : Set (Fin n → Fin 3))
    (hw : ∀ u ∈ T, Function.Injective (Function.uncurry (window ∘ u)))
    (hb : ∀ u ∈ T, ∀ x : Fin n → Fin 3, (∀ j, marked x j ↔ ∃ i, u i = j) →
      (∀ i, jump x (u i) = label k i) → x ∈ B)
    (w : ℝ) (hw' : w ≤ (iidColors n p).toMeasure.real {x | ∀ i, ¬ marked x i}) :
    ENNReal.ofReal (((n:ℝ)*(p.val 0 * p.val 1 * p.val 2))^(k.1+k.2.1) *
      ((n:ℝ)*((p.val 1)^2 * p.val 2))^k.2.2 *
      (w - Fintype.card (Mark k) * (p.val 2+p.val 2)) / ((k.1.factorial * (k.2.1.factorial * k.2.2.factorial) : ℕ):ℝ)) *
      (Measure.pi fun _ : Mark k => volume.restrict (Set.Ico (0:ℝ) 1))
        (⋃ u ∈ T, Set.univ.pi fun i => cell (u i)) ≤
    (iidColors n p).toMeasure {x | x ∈ B ∧ markedCounts x = k} := by
  have hi : ∀ u ∈ T, Function.Injective u := by
    intro u hu i j he
    exact congrArg Prod.fst (hw u hu (a₁ := (i,1)) (a₂ := (j,1)) he)
  have h := placement_sum p T B hi hw hb
  have hc : (Measure.pi fun _ : Mark k => volume.restrict (Set.Ico (0:ℝ) 1))
      (⋃ u ∈ T, Set.univ.pi fun i => cell (u i)) ≤
      (T.card:ℝ≥0∞) * ENNReal.ofReal ((1/(n:ℝ))^Fintype.card (Mark k)) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun u _ => cell_box_bound u
  refine (mul_le_mul_right hc _).trans ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul' (by positivity),ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  have hd : 0 < ((k.1.factorial * (k.2.1.factorial * k.2.2.factorial) : ℕ):ℝ) := by positivity
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [div_mul_eq_mul_div,div_le_iff₀ hd,mul_comm _ ((k.1.factorial * (k.2.1.factorial * k.2.2.factorial) : ℕ):ℝ)]
  refine le_trans ?_ h
  have e : Fintype.card (Mark k) = (k.1+k.2.1)+k.2.2 := by simp [add_assoc]
  have hp := p.property.1 0
  have hp' := p.property.1 1
  have hp'' := p.property.1 2
  calc
    _ = (T.card:ℝ) * (((p.val 0 * p.val 1 * p.val 2)^(k.1+k.2.1) *
          ((p.val 1)^2 * p.val 2)^k.2.2) *
          (w - Fintype.card (Mark k) * (p.val 2 + p.val 2))) := by
      rw [e,mul_pow (n:ℝ),mul_pow (n:ℝ),one_div,inv_pow,pow_add (n:ℝ) (k.1+k.2.1)]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sub_le_sub hw' le_rfl) (by positivity)) (by positivity)


end ClosedDiskPhaseDiagramRandomThreeColorCyclic
