/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BigNest

/-! # Counting bridges with a nested excursion of almost full length -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Real Finset

theorem nest_count {K j : ℕ} (hj : 3*K ≤ j) (g : DyckWord → ℝ)
    (hg : ∀ d, 0 ≤ g d) (z : ℝ) (hz : 0 ≤ z)
    (h : ∀ l v r : DyckWord, (l+(v.nest+r)).semilength = j →
      2*j ≤ v.nest.toList.length + 4*K → z ≤ g (l+(v.nest+r))) :
    ((∑ i ∈ range K, (catalan i:ℝ)/4^i)^2 / 4) * catalan j * z ≤
      ∑ d ∈ bridges j, g d := by
  refine le_trans (b := ∑ a ∈ range K, ∑ b ∈ range K, ∑ _l ∈ bridges a,
    ∑ _v ∈ bridges (j-(a+b+1)), ∑ _r ∈ bridges b, z) ?_ ?_
  · rw [sq,sum_mul_sum]
    simp only [sum_div,sum_mul]
    refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
    simp only [mem_range] at ha hb
    simp only [sum_const,nsmul_eq_mul,card_bridges]
    have ht := catalan_lower (j-(a+b+1)) j (by omega)
    rw [show j-(j-(a+b+1)) = a+b+1 by omega,pow_succ,pow_add] at ht
    calc
      _ = (catalan a:ℝ) * ((catalan j / (4^a * 4^b * 4)) * (catalan b * z)) := by ring
      _ ≤ _ := by gcongr
  simp_rw [sum_sigma']
  refine sum_le_sum_of_injOn (fun p => p.2.2.1 + (p.2.2.2.1.nest + p.2.2.2.2))
    ?_ ?_ ?_ (fun a _ _ => hg a)
  · rintro ⟨a,b,l,v,r⟩ hp ⟨a',b',l',v',r'⟩ hp' he
    simp only [mem_coe,mem_sigma,mem_range,mem_bridges] at hp hp'
    change l + (v.nest + r) = l' + (v'.nest + r') at he
    obtain ⟨rfl,rfl,rfl⟩ := nested_unique he
      (by rw [DyckWord.semilength_nest]; omega) (by rw [DyckWord.semilength_nest]; omega)
    have : a = a' := by omega
    have : b = b' := by omega
    subst a' b'
    rfl
  · intro d hd
    obtain ⟨⟨a,b,l,v,r⟩,hp,rfl⟩ := mem_image.mp hd
    simp only [mem_sigma,mem_range,mem_bridges] at hp
    simp only [mem_bridges,DyckWord.semilength_add,DyckWord.semilength_nest]
    omega
  rintro ⟨a,b,l,v,r⟩ hp
  simp only [mem_sigma,mem_range,mem_bridges] at hp
  apply h l v r
  · simp only [DyckWord.semilength_add,DyckWord.semilength_nest]; omega
  rw [← DyckWord.two_mul_semilength_eq_length,DyckWord.semilength_nest]
  omega

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
