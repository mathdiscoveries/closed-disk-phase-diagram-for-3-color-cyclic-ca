/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ForestBias

/-! # Splitting the ordered sequence at a marked boundary -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Finset

theorem sum_split (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (n+1), ∑ a ∈ forests i, ∑ _b ∈ forests (n-i), f a.length =
    ∑ s ∈ forests n, ∑ i ∈ range (s.length+1), f i := by
  conv_lhs => enter [2,i]; rw [sum_sigma']
  rw [sum_sigma',sum_sigma']
  apply sum_bij (fun p _ => ⟨p.2.1 ++ p.2.2,p.2.1.length⟩)
  · rintro ⟨i,a,b⟩ h
    simp only [mem_sigma,mem_range,mem_forests] at h
    simp only [mem_sigma,mem_range,mem_forests,encode,List.flatMap_append,List.length_append]
    unfold encode at h
    omega
  · rintro ⟨i,a,b⟩ h ⟨j,c,d⟩ h' he
    have hl : a.length = c.length := congrArg (fun p : Σ _ : List DyckWord, ℕ => p.2) he
    have hu : a ++ b = c ++ d := congrArg Sigma.fst he
    obtain ⟨rfl,rfl⟩ := List.append_inj hu hl
    simp only [mem_sigma,mem_forests] at h h'
    have : i = j := h.2.1.symm.trans h'.2.1
    subst j
    rfl
  · rintro ⟨s,i⟩ h
    simp only [mem_sigma,mem_range,mem_forests] at h
    have he : (encode (s.take i)).length + (encode (s.drop i)).length = n := by
      rw [← List.length_append,encode,encode,← List.flatMap_append,List.take_append_drop]
      exact h.1
    refine ⟨⟨(encode (s.take i)).length,s.take i,s.drop i⟩,?_,?_⟩
    · exact mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega),mem_sigma.mpr
        ⟨mem_forests.mpr rfl,mem_forests.mpr (by dsimp only; omega)⟩⟩
    simp [List.take_append_drop,min_eq_left (show i ≤ s.length by omega)]
  · intros; rfl

theorem total_split (n k : ℕ) :
    pool (k+2) n (fun _ => True) =
    ((k:ℝ)+1) * ∑ i ∈ range (n+1), pool (k+1) i (fun _ => True) *
        pool 1 (n-i) (fun _ => True) := by
  simp only [pool,ite_true]
  simp_rw [factor_sum k,← mul_sum]
  congr 1
  rw [← sum_split n (factor (k+1))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by simp [factor]

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
