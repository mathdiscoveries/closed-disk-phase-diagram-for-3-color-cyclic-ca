/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Ladder
public import Mathlib.Data.List.Rotate

/-! # Cyclic averaging of first-passage lengths -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Finset

theorem sum_forests {n : ℕ} (hn : 0 < n) (f : List DyckWord → ℝ) :
    ∑ s ∈ forests n, f s =
    ∑ j ∈ range ((n+1)/2), ∑ d ∈ bridges j, ∑ s ∈ forests (n-(2*j+1)), f (d::s) := by
  symm
  conv_lhs => enter [2,j]; rw [sum_sigma']
  rw [sum_sigma']
  apply Finset.sum_bij (fun p _ => p.2.1 :: p.2.2)
  · rintro ⟨j,d,s⟩ h
    simp only [mem_sigma,mem_range,mem_bridges,mem_forests] at h
    simp only [mem_forests,encode_cons,List.length_append,block_length]
    omega
  · rintro ⟨j,d,s⟩ h ⟨k,e,t⟩ he hh
    simp only [mem_sigma,mem_bridges] at h he
    obtain ⟨rfl,rfl⟩ := List.cons.inj hh
    have : j = k := h.2.1.symm.trans he.2.1
    subst k
    rfl
  · rintro (_|⟨d,s⟩) hs
    · simp [encode] at hs
      omega
    simp only [mem_forests,encode_cons,List.length_append,block_length] at hs
    exact ⟨⟨d.semilength,d,s⟩,by
      exact mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega),mem_sigma.mpr ⟨mem_bridges.mpr rfl,
        mem_forests.mpr (by dsimp only; omega)⟩⟩,rfl⟩
  · intros; rfl

/-- Length seen at the chosen root of a sequence. -/
def firstSize (s : List DyckWord) : ℕ :=
  if h : 0 < s.length then (block s[0]).length else 0

theorem length_sum (s : List DyckWord) :
    (encode s).length = ∑ i ∈ range s.length, firstSize (s.rotate i) := by
  rw [encode,List.length_flatMap,Finset.sum_range]
  conv_lhs => rw [← List.ofFn_get s,List.map_ofFn,List.sum_ofFn]
  refine sum_congr rfl fun i _ => ?_
  have h : 0 < s.length := Nat.zero_lt_of_lt i.isLt
  simp only [firstSize,List.length_rotate,dite_eq_left h,List.getElem_rotate,zero_add,
    Nat.mod_eq_of_lt i.isLt,Function.comp_apply,List.get_eq_getElem]

theorem length_perm {s t : List DyckWord} (h : s.Perm t) :
    (encode s).length = (encode t).length := (h.flatMap_right block).length_eq

theorem forest_average (n : ℕ) (f : List DyckWord → ℝ)
    (hf : ∀ s t, List.Perm s t → f s = f t) :
    (n:ℝ) * ∑ s ∈ forests n, f s =
    ∑ s ∈ forests n, s.length * (firstSize s:ℝ) * f s := by
  let A := (forests n).sigma (fun s => range s.length)
  have hrot : ∑ p ∈ A, (firstSize (p.1.rotate p.2):ℝ) * f p.1 =
      ∑ p ∈ A, (firstSize p.1:ℝ) * f p.1 := by
    apply sum_bij (fun p _ => ⟨p.1.rotate p.2,p.2⟩)
    · rintro ⟨s,i⟩ h
      simpa [A,length_perm (s.rotate_perm i)] using h
    · rintro ⟨s,i⟩ _ ⟨t,j⟩ _ h
      have : i = j := congrArg (fun p : (Σ _ : List DyckWord, ℕ) => p.2) h
      subst j
      have : s = t := List.rotate_eq_rotate.mp (congrArg Sigma.fst h)
      rw [this]
    · rintro ⟨s,i⟩ hi
      have hl : i < s.length := mem_range.mp (mem_sigma.mp hi).2
      refine ⟨⟨s.rotate (s.length-i),i⟩,?_,?_⟩
      · simpa [A,length_perm (s.rotate_perm (s.length-i))] using hi
      simp [List.rotate_rotate,Nat.sub_add_cancel hl.le]
    · rintro ⟨s,i⟩ _
      simp [hf _ _ (s.rotate_perm i)]
  unfold A at hrot
  rw [sum_sigma,sum_sigma] at hrot
  simp only [sum_const,card_range,nsmul_eq_mul,← mul_assoc] at hrot
  rw [← hrot,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [← sum_mul,← Nat.cast_sum,← length_sum,mem_forests.mp hs]

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
