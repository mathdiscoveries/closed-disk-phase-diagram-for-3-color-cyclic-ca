/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ColorEvents

/-! # Probability that a grid block misses a given color -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n] (p : ColorProbTriple)

theorem miss_block (a : Fin 3) (L : ℕ) (hl : L ≤ n) (r : ℕ) :
    (iidColors n p).toMeasure {x | ¬ ∃ j : ℕ, j < L ∧
      x (((r:ℤ)*L+j : ℤ) : Fin n) = a} = ENNReal.ofReal ((1-p.val a)^L) := by
  let v := fun j : ℕ => (((r:ℤ)*L+j : ℤ) : Fin n)
  have hv : Set.InjOn v (Finset.range L : Set ℕ) := by
    intro i hi j hj h
    simp only [v,Int.cast_add,Int.cast_natCast,add_right_inj] at h
    have h' := congrArg Fin.val h
    rwa [Fin.val_natCast,Fin.val_natCast,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hl),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hl)] at h'
  have he := miss_sites p ((Finset.range L).image v) a
  rw [Finset.card_image_of_injOn hv,Finset.card_range] at he
  rw [← he]
  congr 1
  ext x
  simp [v]

theorem empty_bound (a : Fin 3) (hn : 3 ≤ n) {ε : ℝ} (hε : ε ∈ Set.Ioo (0:ℝ) (1/2))
    (hlarge : 4 ≤ ε*n) :
    (iidColors n p).toMeasure {x | ¬ ∀ r : ℕ, r < ⌈(n:ℝ)/⌊ε*n/2⌋₊⌉₊ →
      ∃ j : ℕ, j < ⌊ε*n/2⌋₊ ∧ x (((r:ℤ)*⌊ε*n/2⌋₊+j : ℤ) : Fin n) = a} ≤
      ENNReal.ofReal ((4/ε+1)*Real.exp (-(ε/4*(n*p.val a)))) := by
  let L := ⌊ε*n/2⌋₊
  let K := ⌈(n:ℝ)/L⌉₊
  have he := hε.1
  have hl : 1 ≤ L := Nat.le_floor (by norm_num; linarith)
  obtain ⟨hk,_,hn',_⟩ := cyclic_block_cover n hn ε hε hl
  let E (r : ℕ) := {x : Fin n → Fin 3 | ¬ ∃ j : ℕ, j < L ∧
    x (((r:ℤ)*L+j : ℤ) : Fin n) = a}
  refine (measure_mono (t := ⋃ r ∈ Finset.range K, E r) ?_).trans
    ((measure_biUnion_finset_le _ _).trans ?_)
  · intro x hx
    simp only [Set.mem_ofPred_eq,not_forall] at hx
    obtain ⟨r,hr,hmiss⟩ := hx
    exact Set.mem_biUnion (Finset.mem_range.mpr hr) hmiss
  have h (r) : (iidColors n p).toMeasure (E r) = ENNReal.ofReal ((1-p.val a)^L) :=
    miss_block p a L (by change 2*L < n at hn'; omega) r
  simp_rw [h,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hp := p.property.1 a
  have hv := sub_nonneg.mpr (color_le p a)
  refine mul_le_mul hk ?_ (by positivity) (by positivity)
  calc
    _ ≤ Real.exp (-p.val a)^L := pow_le_pow_left₀ hv (by linarith [Real.add_one_le_exp (-p.val a)]) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      have hL : ε*n/4 ≤ (L:ℝ) := by
        have hL' : ε*n/2 < (L:ℝ) + 1 := Nat.lt_floor_add_one _
        linarith
      linarith [mul_le_mul_of_nonneg_right hL hp]

theorem empty_vanish {f : ℕ → ℕ} {q : ℕ → ColorProbTriple} {a : Fin 3} {ε : ℝ}
    (hε : 0 < ε) (h : Tendsto (fun i => (f i:ℝ)*(q i).val a) atTop atTop) :
    Tendsto (fun i => ENNReal.ofReal ((4/ε+1)*Real.exp (-(ε/4*((f i:ℝ)*(q i).val a)))))
      atTop (𝓝 0) := by
  have ht := (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (h.const_mul_atTop (by positivity : 0 < ε/4)))).const_mul (4/ε+1)
  simpa only [mul_zero,Function.comp_def,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
