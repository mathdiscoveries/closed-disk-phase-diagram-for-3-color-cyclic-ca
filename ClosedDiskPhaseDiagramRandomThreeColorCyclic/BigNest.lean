/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BinomialLimit

/-! # Uniqueness of a long nested excursion -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Real Finset

open DyckStep

theorem nested_left {l v r l' v' r' : DyckWord}
    (he : l + (v.nest + r) = l' + (v'.nest + r'))
    (h : l'.toList.length < l.toList.length + v.nest.toList.length) :
    l'.toList.length ≤ l.toList.length := by
  by_contra! hl
  replace he := congrArg DyckWord.toList he
  change l.toList ++ (v.nest.toList ++ r.toList) =
    l'.toList ++ (v'.nest.toList ++ r'.toList) at he
  have hh := congrArg (List.take l'.toList.length) he
  rw [List.take_left,List.take_append,List.take_of_length_le hl.le,
    List.take_append_of_le_length (by omega)] at hh
  have hlt := (DyckWord.IsNested.nest (p := v)).2
    (i := l'.toList.length-l.toList.length) (by omega) (by omega)
  have hc := l'.count_U_eq_count_D
  rw [← hh,List.count_append,List.count_append,l.count_U_eq_count_D] at hc
  omega

theorem nested_unique {l v r l' v' r' : DyckWord}
    (he : l + (v.nest + r) = l' + (v'.nest + r'))
    (h : l'.semilength < v.nest.semilength)
    (h' : l.semilength < v'.nest.semilength) :
    l = l' ∧ v = v' ∧ r = r' := by
  have hb (a b c : DyckWord) (ha : a.semilength < b.semilength) :
      a.toList.length < c.toList.length + b.toList.length := by
    rw [← DyckWord.two_mul_semilength_eq_length,← DyckWord.two_mul_semilength_eq_length,
      ← DyckWord.two_mul_semilength_eq_length]
    omega
  have hh := le_antisymm (nested_left he.symm (hb _ _ _ h')) (nested_left he (hb _ _ _ h))
  have hl : l = l' := by
    have hs := congrArg (fun d : DyckWord => d.toList.take l.toList.length) he
    change (l.toList ++ (v.nest+r).toList).take _ = (l'.toList ++ (v'.nest+r').toList).take _ at hs
    rw [List.take_left,hh,List.take_left] at hs
    exact DyckWord.ext hs
  subst l'
  have hw := add_left_cancel he
  have hv := congrArg DyckWord.insidePart hw
  simp [DyckWord.nest_ne_zero] at hv
  subst v'
  exact ⟨rfl,rfl,add_left_cancel hw⟩

theorem catalan_ratio (n : ℕ) : (catalan n : ℝ) / 4^n = central n / ((n:ℝ)+1) := by
  have he : ((n:ℝ)+1)*catalan n = n.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  rw [central,← he]
  field_simp

theorem catalan_lower (i j : ℕ) (h : i ≤ j) :
    (catalan j:ℝ) / 4^(j-i) ≤ catalan i := by
  have hc : Antitone central := by
    refine antitone_nat_of_succ_le fun n => ?_
    rw [central_next]
    exact mul_le_of_le_one_right (central_pos n).le (by rw [div_le_one (by positivity)]; linarith)
  have ht : (catalan j:ℝ)/4^j ≤ (catalan i:ℝ)/4^i := by
    rw [catalan_ratio,catalan_ratio]
    exact div_le_div₀ (central_pos i).le (hc h) (by positivity) (by gcongr)
  rw [show (4:ℝ)^j = 4^(j-i)*4^i by rw [← pow_add,Nat.sub_add_cancel h],← div_div] at ht
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < (4:ℝ)^i)).mp ht

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
