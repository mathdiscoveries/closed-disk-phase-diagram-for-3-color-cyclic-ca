/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Punctured

/-! # Cyclic coordinates with the least frequent color last -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

/-- Cyclic symmetry allows a different choice of the least color at each size. -/
theorem least_last (p : ColorProbTriple) :
    ∃ q : ColorProbTriple, (∀ i, q.val 2 ≤ q.val i) ∧
      ∀ n, intensity n p = intensity n q ∧ phase n p = phase n q ∧
        minCount n p = n * q.val 2 := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ p.val Finset.univ_nonempty
  let r := j - 2
  let q : ColorProbTriple := ⟨fun i => p.val (i+r), fun i => p.property.1 _,
    (Equiv.sum_comp (Equiv.addRight r) p.val).trans p.property.2⟩
  have he : q.val 2 = p.val j := by simp [q,r]
  have hm (i) : p.val j ≤ p.val i := hj i (Finset.mem_univ i)
  refine ⟨q,fun i => he.le.trans (hm _), fun n => ⟨?_,?_,?_⟩⟩
  · have hi (v : ColorProbTriple) : intensity n v = n * ∏ a, v.val a := by
      rw [Fin.prod_univ_three, intensity]; ring
    rw [hi,hi]
    exact congrArg ((n:ℝ) * ·) (Equiv.prod_comp (Equiv.addRight r) p.val).symm
  · have hs (a : Fin 3) : spike n q a = spike n p (a+r) := by
      simp only [spike, q, add_right_comm a (1 : Fin 3) r]
    simp only [phase,hs]
    exact congrArg (fun y : ℝ => Complex.exp (↑(2 * Real.pi * y) * Complex.I))
      (Equiv.sum_comp (Equiv.addRight r) (fun a => spike n p a / (1 + spike n p a))).symm
  · rw [minCount,he]
    congr 1
    refine le_antisymm ?_ (le_min (hm _) (le_min (hm _) (hm _)))
    fin_cases j <;> simp

theorem extract_colors (p : ℕ → ColorProbTriple) :
    ∃ (x : Fin 3 → ℝ) (g : ℕ → ℕ), StrictMono g ∧
      (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 = 1 ∧
      ∀ i, Tendsto (fun n => (p (g n)).val i) atTop (𝓝 (x i)) := by
  have hb (n) : (p n).val ∈ Set.Icc (0 : Fin 3 → ℝ) 1 := by
    refine ⟨(p n).property.1, fun i => ?_⟩
    exact (Finset.single_le_sum (f := (p n).val) (fun j _ => (p n).property.1 j)
      (Finset.mem_univ i)).trans_eq (p n).property.2
  obtain ⟨x,hx,g,hg,ht⟩ := isCompact_Icc.tendsto_subseq hb
  have h (i) : Tendsto (fun n => (p (g n)).val i) atTop (𝓝 (x i)) :=
    tendsto_pi_nhds.mp ht i
  refine ⟨x,g,hg,hx.1,?_,h⟩
  apply tendsto_nhds_unique (((h 0).add (h 1)).add (h 2))
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  exact (by simpa [Fin.sum_univ_three] using (p (g n)).property.2.symm)

theorem rotate_turn (n : ℕ) (p : ColorProbTriple) (j : Fin 3) :
    phase n p = turn (spike n p j) * turn (spike n p (j+1)) * turn (spike n p (j+2)) := by
  rw [phase_factor]
  fin_cases j <;> norm_num [Fin.reduceAdd] <;> ring

/-- In the one-dominant-color case the cutoff deletes the incoming term. -/
theorem dominant_phase {f : ℕ → ℕ} {p : ℕ → ColorProbTriple} {a : ℝ} (j : Fin 3)
    (ha : Tendsto (fun n => intensity (f n) (p n)) atTop (𝓝 a))
    (hu : Tendsto (fun n => (p n).val j) atTop (𝓝 1))
    (hv : Tendsto (fun n => (p n).val (j+1)) atTop (𝓝 0))
    (hm : Tendsto (fun n => (f n:ℝ) * (p n).val (j+1)) atTop atTop) :
    Tendsto (fun n => phase (f n) (p n)) atTop (𝓝 1) := by
  have h₀ : Tendsto (fun n => (f n:ℝ) * (p n).val j ^ 2 * (p n).val (j+1)) atTop atTop := by
    apply (hm.atTop_mul_pos (by norm_num : (0:ℝ) < 1^2) (hu.pow 2)).congr'
    filter_upwards with n
    ring
  have h₁ : Tendsto (fun n => (f n:ℝ) * (p n).val (j+1) ^ 2 * (p n).val (j+2))
      atTop (𝓝 0) := by
    have ht := (ha.mul hv).div hu one_ne_zero
    rw [mul_zero,zero_div] at ht
    apply ht.congr'
    filter_upwards [hu.eventually_ne one_ne_zero] with n hn
    rw [Pi.div_apply, div_eq_iff hn,intensity]
    fin_cases j <;> norm_num [Fin.reduceAdd] <;> ring
  have hA : Tendsto (fun n => turn (spike (f n) (p n) j)) atTop (𝓝 1) :=
    turn_cutoff (fun n => (p n).val (j+1) ≤ 1/2) (turn_diverges.comp h₀) rfl
  have hB : Tendsto (fun n => turn (spike (f n) (p n) (j+1))) atTop (𝓝 1) := by
    simp only [spike,add_assoc,show (1 : Fin 3)+1 = 2 by decide]
    exact turn_cutoff (fun n => (p n).val (j+2) ≤ 1/2) (turn_limit le_rfl h₁) turn_zero
  have hC : Tendsto (fun n => turn (spike (f n) (p n) (j+2))) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hu.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with n hn
    simp only [spike,add_assoc,show (2 : Fin 3)+1 = 0 by decide,add_zero,ite_eq_right hn.not_ge,turn_zero]
  simp_rw [rotate_turn _ _ j]
  simpa only [one_mul] using (hA.mul hB).mul hC

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
