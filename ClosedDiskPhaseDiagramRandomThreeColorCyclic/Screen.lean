/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.NestCount
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.TotalBound

/-! # Intervals enclosing every compatible normalized gap -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Real Finset

/-- Test an open set against lower estimates from nested excursions and upper
estimates from whole blocks. The two initial bounds carry earlier selections. -/
def screen (U : Set TimePoint) (η a b w : ℝ) (s : List DyckWord) : Prop :=
  ∀ t : TimePoint, a ≤ t.val + η →
    (∀ l v r : DyckWord, l + (v.nest+r) ∈ s → w * v.nest.toList.length ≤ t.val + η) →
    (t.val ≤ b + η ∨ ∃ d ∈ s, t.val ≤ w * (block d).length + η) → t ∈ U

theorem screen_perm (U : Set TimePoint) (η a b w : ℝ) (s t : List DyckWord)
    (h : s.Perm t) : screen U η a b w s ↔ screen U η a b w t := by
  simp only [screen,h.mem_iff]

theorem screen_cons {U : Set TimePoint} {η a b w : ℝ} {s : List DyckWord}
    {l v r : DyckWord} {L : ℝ} (hl : L ≤ w * v.nest.toList.length)
    (hs : screen U η (max a L) (max b (w * (block (l+(v.nest+r))).length)) w s) :
    screen U η a b w ((l+(v.nest+r))::s) := by
  intro t ha ht hb
  refine hs t (max_le ha (hl.trans (ht l v r List.mem_cons_self)))
    (fun l' v' r' h => ht l' v' r' (List.mem_cons_of_mem _ h)) ?_
  rcases hb with hb|⟨d,hd,hb⟩
  · exact Or.inl (hb.trans (by gcongr; exact le_max_left _ _))
  rcases List.mem_cons.mp hd with rfl|hd
  · exact Or.inl (hb.trans (by gcongr; exact le_max_right _ _))
  exact Or.inr ⟨_,hd,hb⟩

theorem pool_mono (k n : ℕ) {P Q : List DyckWord → Prop}
    (h : ∀ s ∈ forests n, P s → Q s) : pool k n P ≤ pool k n Q := by
  refine sum_le_sum fun s hs => ?_
  by_cases hp : P s
  · rw [ite_eq_left hp,ite_eq_left (h s hs hp)]
  rw [ite_eq_right hp]
  split
  · exact factor_pos _ _
  exact le_rfl

theorem block_fits {d : DyckWord} {s : List DyckWord} (h : d ∈ s) :
    (block d).length ≤ (encode s).length := by
  induction s with
  | nil => simp at h
  | cons e s ih =>
    rw [encode_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    exact (ih h).trans (Nat.le_add_left _ _)

theorem screen_weight (U : Set TimePoint) (η a b w : ℝ) (hw : 0 ≤ w)
    (k n j K : ℕ) (hj : 3*K ≤ j) :
    ((∑ i ∈ range K, (catalan i:ℝ)/4^i)^2 / 4) * catalan j *
      pool (k+1) (n-(2*j+1)) (screen U η
        (max a (w * (↑(2*j+1:ℕ) - (4*(K:ℝ)+1))))
        (max b (w * (↑(2*j+1:ℕ)))) w) ≤
    ∑ d ∈ bridges j, pool (k+1) (n-(2*j+1)) (fun s => screen U η a b w (d::s)) := by
  refine nest_count hj _ (fun _ => pool_nonneg _ _ _) _ (pool_nonneg _ _ _) ?_
  intro l v r he hl
  refine pool_mono _ _ fun s _ hs => screen_cons (L := w * (↑(2*j+1:ℕ) - (4*(K:ℝ)+1))) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ hw
    rw [sub_le_iff_le_add]
    exact_mod_cast (show 2*j+1 ≤ v.nest.toList.length + (4*K+1) by omega)
  rw [block_length,he]
  exact hs

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
