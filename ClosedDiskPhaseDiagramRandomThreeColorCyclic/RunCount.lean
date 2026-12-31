/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.RunSigns
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Variation

/-! # Concentration of the number of changes of level -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem active_pair (p : ColorProbTriple) {i j : Fin n} (hne : i ≠ j) :
    let A := fun k => {x : Fin n → Fin 3 | k ∈ activeSites (runCode ∅ x)}
    let μ := (iidColors n p).toMeasure
    μ.real (A i ∩ A j) ≤ μ.real (A i) * μ.real (A j) := by
  intro A μ
  by_cases he : (A i ∩ A j).Nonempty
  · obtain ⟨x,hx,hy⟩ := he
    have hl (k) (hk : x ∈ A k) : 3 ≤ runLength x k := by
      by_contra! hh
      simp [A,activeSites,runCode,hh.not_ge] at hk
    have hi := hl i hx
    have hj := hl j hy
    have hd : Disjoint (Set.range (window (i-1))) (Set.range (window (j-1))) := by
      have hs (k : Fin n) (a : Fin 3) : ∃ u : ℕ, u < 3 ∧ window (k-1:Fin n) a = k-u := by
        fin_cases a
        · exact ⟨2,by decide,by simp [window,sub_sub,one_add_one_eq_two]⟩
        · exact ⟨1,by decide,by simp [window]⟩
        exact ⟨0,by decide,by simp [window]⟩
      rw [Set.disjoint_left]
      rintro _ ⟨a,rfl⟩ ⟨b,h⟩
      obtain ⟨u,hu,eu⟩ := hs i a
      obtain ⟨v,hv,ev⟩ := hs j b
      rw [eu,ev] at h
      by_cases ha : u = 0
      · subst u
        simp only [Nat.cast_zero,sub_zero] at h
        by_cases hb : v = 0
        · simp [hb,hne.symm] at h
        exact (long_run hj).2.2.2 v (by omega) (by omega) (by rw [h,(long_run hi).1])
      by_cases hb : v = 0
      · subst v
        simp only [Nat.cast_zero,sub_zero] at h
        exact (long_run hi).2.2.2 u (by omega) (by omega) (by rw [← h,(long_run hj).1])
      exact run_separate (long_run hi) (long_run hj) hne (by omega : 0 < u) (by omega)
        (by omega : 0 < v) (by omega) h.symm
    have ha (k : Fin n) (s : Set (Fin n)) (hs : Set.range (window (k-1)) ⊆ s)
        (y z : Fin n → Fin 3) (hyz : Set.EqOn y z s) : y ∈ A k → z ∈ A k := by
      have hh : y ∘ window (k-1) = z ∘ window (k-1) :=
        funext fun a => hyz (hs ⟨a,rfl⟩)
      simp [A,activeSites,active_local,hh]
    exact (iid_disjoint p _ (ha i _ Set.Subset.rfl)
      (ha j _ (fun _ h h' => Set.disjoint_left.mp hd h' h))).le
  rw [Set.not_nonempty_iff_eq_empty.mp he,measureReal_empty]
  exact mul_nonneg measureReal_nonneg measureReal_nonneg

/-- Number of changes on a selection of sites divided by its expected
full-ring count. -/
def sampleCount (p : ColorProbTriple) (s : Finset (Fin n)) (v : Fin n → ℤ) : ℝ :=
  ((s ∩ activeSites v).card:ℝ) / (2 * intensity n p)

theorem count_variance (p : ColorProbTriple) (hn : 3 ≤ n) (hp : 0 < intensity n p)
    (s : Finset (Fin n)) :
    let μ := (iidColors n p).toMeasure
    let X := fun x => sampleCount p s (runCode ∅ x)
    (∫ x, X x ∂μ) = (s.card:ℝ)/n ∧ variance X μ ≤ 1 / (2 * intensity n p) := by
  intro μ X
  let A := fun i => {x : Fin n → Fin 3 | i ∈ activeSites (runCode ∅ x)}
  let Y := fun i => (A i).indicator (fun _ => (1:ℝ))
  let q := 2 * (p.val 0 * p.val 1 * p.val 2)
  have he : (n:ℝ) * q = 2 * intensity n p := by unfold intensity q; ring
  have hq : 0 < q := pos_of_mul_pos_right (he.trans_gt (by positivity)) (by positivity)
  have hX (x) : X x = (∑ i ∈ s, Y i x) / (2 * intensity n p) := by
    simp only [X,sampleCount,Y,Set.indicator,A,Set.mem_ofPred_eq]
    have hh : ((s ∩ activeSites (runCode ∅ x)).card:ℝ) =
        ∑ _i ∈ s.filter (fun i => i ∈ activeSites (runCode ∅ x)), (1:ℝ) := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one,
        show (s.filter fun i => i ∈ activeSites (runCode ∅ x)) = s ∩ activeSites (runCode ∅ x)
          by ext; simp]
    rw [hh,Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> rfl
  have hs : (∫ x, ∑ i ∈ s, Y i x ∂μ) = (s.card:ℝ)*q := by
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    have hy (i) : (∫ x, Y i x ∂μ) = q := by
      unfold Y
      rw [integral_indicator (Set.toFinite _).measurableSet,setIntegral_const,smul_eq_mul,mul_one]
      exact active_mass hn p i
    simp [hy]
  constructor
  · simp_rw [hX]
    rw [integral_div,hs,← he,mul_div_mul_right _ _ hq.ne']
  have hy (i j) : (∫ x, Y i x * Y j x ∂μ) ≤ q*q + if i = j then q else 0 := by
    have hh : (fun x => Y i x * Y j x) = (A i ∩ A j).indicator (fun _ => (1:ℝ)) := by
      ext x
      simp only [Y,Set.indicator,Set.mem_inter_iff]
      split_ifs <;> simp only [mul_zero,mul_one] <;> tauto
    rw [hh,integral_indicator (Set.toFinite _).measurableSet,setIntegral_const,smul_eq_mul,mul_one]
    split
    · subst j
      rw [Set.inter_self,show μ.real (A i) = q from active_mass hn p i]
      nlinarith
    rename_i hij
    rw [add_zero]
    exact (active_pair p hij).trans_eq (congrArg₂ _ (active_mass hn p i) (active_mass hn p j))
  have hu : (∫ x, (∑ i ∈ s, Y i x)^2 ∂μ) ≤ s.card*q + (s.card*q)^2 := by
    simp_rw [sq,Finset.sum_mul,Finset.mul_sum]
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    refine le_trans (b := ∑ i ∈ s, ∑ j ∈ s, (q*q + if i = j then q else 0)) ?_ ?_
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
      exact Finset.sum_le_sum fun j _ => hy i j
    simp [Finset.sum_add_distrib]
    linarith
  have hm : MemLp X 2 μ := (memLp_two_iff_integrable_sq (.of_discrete)).mpr Integrable.of_finite
  rw [variance_eq_sub hm]
  simp_rw [Pi.pow_apply,hX,div_pow]
  rw [integral_div,integral_div,hs,div_pow,← sub_div]
  have hb : (s.card:ℝ)*q ≤ 2*intensity n p := by
    rw [← he]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa using Finset.card_le_univ s)) hq.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (show (∫ x, (∑ i ∈ s, Y i x)^2 ∂μ) -
    (s.card*q)^2 ≤ 2 * intensity n p by linarith) hp.le]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
