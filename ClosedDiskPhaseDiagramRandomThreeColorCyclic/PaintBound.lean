/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PaintCount

/-! # An open event bounded below by disjoint binary ring configurations -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


variable {n m : ℕ} {a : Fin 3} {p : ColorProbTriple}

theorem binomial_weight (c : ℝ≥0) (u v : ℕ) (hu : u ≤ v * m.factorial)
    (hp : p.val 0 = 1 - (c:ℝ)/n) (hq : p.val a = (c:ℝ)/n) :
    ENNReal.ofReal ((1-(c:ℝ)/n)^n * (c:ℝ)^m / m.factorial) *
      (u * ENNReal.ofReal ((1/(n:ℝ))^m)) ≤
    v * (ENNReal.ofReal (p.val a)^m * ENNReal.ofReal (p.val 0)^(n-m)) := by
  have hn := p.property.1 0
  have hna := p.property.1 a
  have he : p.val 0 ≤ 1 := hp.trans_le (sub_le_self _ (by positivity))
  rw [← hp,← ENNReal.ofReal_pow (p.property.1 a), ← ENNReal.ofReal_pow hn,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hs : (u:ℝ) ≤ v * (m.factorial:ℝ) := by exact_mod_cast hu
  calc
    _ ≤ (p.val 0)^n * (c:ℝ)^m / m.factorial * ((v * (m.factorial:ℝ)) * (1/(n:ℝ))^m) := by
      gcongr
    _ = v * (p.val a ^ m * p.val 0 ^ n) := by
      rw [hq,div_pow,one_pow,div_pow]
      have hf : (m.factorial:ℝ) ≠ 0 := by positivity
      field_simp
    _ ≤ _ := by
      gcongr _ * (_ * ?_)
      exact pow_le_pow_of_le_one hn he (Nat.sub_le _ _)

variable [NeZero n]

theorem paint_lower (ha : a ≠ 0) (c : ℝ≥0)
    (hp : p.val 0 = 1 - (c:ℝ)/n) (hq : p.val a = (c:ℝ)/n)
    (S : Set TimePoint) (T : Finset (Mark (0,0,m) → Fin n))
    (hi : ∀ u ∈ T, Function.Injective u ∧ scaled (paint a u) ∈ S) :
    ENNReal.ofReal ((1-(c:ℝ)/n)^n * (c:ℝ)^m / m.factorial) *
      (Measure.pi fun _ : Mark (0,0,m) => volume.restrict (Set.Ico (0:ℝ) 1))
        (⋃ u ∈ T, Set.univ.pi fun i => cell (u i)) ≤
    (iidColors n p).toMeasure
      {x | scaled x ∈ S ∧ (Finset.univ.filter (fun j => x j = a)).card = m} := by
  let X := T.image (paint a)
  have he : Fintype.card (Mark (0,0,m)) = m := by simp [Mark]
  have hl : T.card ≤ X.card * m.factorial := by
    simpa only [he] using paint_multiplicity ha T (fun u hu => (hi u hu).1)
  refine le_trans ?_ (le_trans (binomial_weight c T.card X.card hl hp hq) ?_)
  · apply mul_le_mul_right
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun u _ => by simpa only [he] using cell_box_bound u
  have hd : Set.PairwiseDisjoint (↑X) (fun x => ({x} : Set (Fin n → Fin 3))) :=
    fun _ _ _ _ h => Set.disjoint_singleton.mpr h
  refine le_trans ?_ (measure_mono (s := ⋃ x ∈ X, ({x} : Set (Fin n → Fin 3))) ?_)
  · rw [measure_biUnion_finset hd (fun x _ => measurableSet_singleton x),
      ← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    rw [paint_mass ha u (hi u hu).1,he]
  intro x hx
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp hx
  obtain rfl : x = y := hxy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
  exact ⟨(hi u hu).2,(paint_count ha u (hi u hu).1).trans he⟩

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
