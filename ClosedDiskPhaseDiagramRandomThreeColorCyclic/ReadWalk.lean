/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Ladder

/-! # Reading first-passage blocks on a periodically lifted walk -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Real Finset

open Fin.CommRing
variable {n : ℕ} [NeZero n] {u : ℤ} {h : ℤ → ℤ} {x y : List Bool}

/-- Every prefix realizes the indicated height change at the specified offset. -/
def reads (h : ℤ → ℤ) (u : ℤ) (x : List Bool) : Prop :=
  ∀ i : ℕ, i ≤ x.length → h (u+i) = h u + rise (x.take i)

theorem reads_end (hr : reads h u x) : h (u+x.length) = h u + rise x := by
  simpa using hr _ le_rfl

theorem reads_split (hr : reads h u (x++y)) :
    reads h u x ∧ reads h (u+x.length) y := by
  have ha : reads h u x := by
    intro i hi
    simpa only [List.take_append_of_le_length hi] using hr i (by simp; omega)
  refine ⟨ha,fun i hi => ?_⟩
  rw [add_assoc,← Nat.cast_add,hr _ (by simp [hi]),List.take_append,
    List.take_of_length_le (by omega),Nat.add_sub_cancel_left,rise_append,
    reads_end ha,add_assoc]

theorem reads_middle {s : List DyckWord} {l v r : DyckWord}
    (hr : reads h u (encode s)) (hm : l+(v.nest+r) ∈ s) :
    ∃ a, reads h a (v.nest.toList.map bit) := by
  induction s generalizing u with
  | nil => simp at hm
  | cons d s ih =>
    obtain ⟨hb,hs⟩ := reads_split (show reads h u (block d ++ encode s) from hr)
    rcases List.mem_cons.mp hm with rfl|hm
    · have hp := (reads_split hb).1
      change reads h u ((l.toList ++ (v.nest.toList ++ r.toList)).map bit) at hp
      rw [List.map_append,List.map_append] at hp
      exact ⟨_,(reads_split (reads_split hp).2).1⟩
    exact ih hs hm

/-- Place the beginning of the word at the negative of the chosen offset. -/
def rotateBits (n : ℕ) [NeZero n] (x : List Bool) (a : ℕ) (i : Fin n) : Bool :=
  x[(i + (a:Fin n)).val]?.getD false

theorem rotate_get {a i : ℕ} (hx : x.length = n) (hi : i < n) :
    rotateBits n x a (↑(-(a:ℤ)+i)) = x[i]'(by omega) := by
  rw [rotateBits,Int.cast_add,Int.cast_neg,Int.cast_natCast,Int.cast_natCast,
    neg_add_cancel_comm,Fin.val_natCast,Nat.mod_eq_of_lt hi,List.getElem?_eq_getElem (by omega)]
  rfl

theorem rotate_reads {a : ℕ} (hx : x.length = n) :
    reads (walkPath (increments (rotateBits n x a))) (-(a:ℤ)) x := by
  intro i hi
  induction i with
  | zero => simp [rise]
  | succ i ih =>
    rw [Nat.cast_succ,← add_assoc,sub_eq_iff_eq_add.mp (walk_step _ _),
      ih (by omega),List.take_succ_eq_append_getElem (by omega),rise_append,
      increments,rotate_get hx (by omega)]
    simp [rise]
    omega

theorem rotate_injective {a : ℕ} (hx : x.length = n) (hy : y.length = n)
    (he : rotateBits n x a = rotateBits n y a) : x = y := by
  apply List.ext_getElem (hx.trans hy.symm)
  intro i hi hi'
  have hh := congrFun he (↑(-(a:ℤ)+i))
  rw [rotate_get hx (by omega),rotate_get hy (by omega)] at hh
  exact hh

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
