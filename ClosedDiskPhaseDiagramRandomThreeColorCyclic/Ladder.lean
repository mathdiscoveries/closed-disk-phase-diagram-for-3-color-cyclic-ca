/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.WordLimit
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Set.Finite.List

/-! # First-passage words and their unique parsing -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open DyckStep

/-- The walk reads an opening bracket as a downward step. -/
def bit : DyckStep → Bool
  | U => false
  | D => true

/-- Height change along a binary string. -/
def rise (w : List Bool) : ℤ := (w.map fun b => if b then (1:ℤ) else -1).sum

theorem rise_append (a b : List Bool) : rise (a ++ b) = rise a + rise b := by
  simp [rise]

theorem rise_map (w : List DyckStep) :
    rise (w.map bit) = (w.count D : ℤ) - w.count U := by
  induction w with
  | nil => simp [rise]
  | cons a w ih =>
    change rise (w.map bit) = _ at ih
    rw [List.map_cons,← List.singleton_append,rise_append,ih]
    cases a <;> simp [bit,rise] <;> omega

/-- The strict first-passage segment coded by a Dyck word. -/
def block (d : DyckWord) := d.toList.map bit ++ [true]

theorem block_length (d : DyckWord) : (block d).length = 2*d.semilength + 1 := by
  simp [block,DyckWord.two_mul_semilength_eq_length]

theorem block_rise (d : DyckWord) : rise (block d) = 1 := by
  rw [block,rise_append,rise_map,d.count_U_eq_count_D]
  simp [rise]

theorem block_before (d : DyckWord) {i : ℕ} (hi : i < (block d).length) :
    rise ((block d).take i) ≤ 0 := by
  simp [block] at hi
  rw [block,List.take_append_of_le_length (by simpa using hi),← List.map_take,rise_map]
  exact sub_nonpos.mpr (by exact_mod_cast d.count_D_le_count_U i)

/-- Read a sequence of strict first-passage segments from left to right. -/
def encode (s : List DyckWord) := s.flatMap block

@[simp] theorem encode_cons (a : DyckWord) (s : List DyckWord) :
    encode (a::s) = block a ++ encode s := rfl

theorem encode_rise (s : List DyckWord) : rise (encode s) = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [encode_cons,rise_append,block_rise,ih]; simp; omega

theorem block_le {a b : DyckWord} {u v : List Bool}
    (h : block a ++ u = block b ++ v) : (block b).length ≤ (block a).length := by
  by_contra! hl
  have he := congrArg (List.take (block a).length) h
  rw [List.take_left,List.take_append_of_le_length hl.le] at he
  have hi := block_before b hl
  rw [← he,block_rise] at hi
  omega

theorem encode_inj : Function.Injective encode := by
  intro s
  induction s with
  | nil =>
    intro t h
    have := congrArg rise h
    rw [encode_rise,encode_rise] at this
    exact (List.length_eq_zero_iff.mp (by simpa using this.symm : t.length = 0)).symm
  | cons a s ih =>
    rintro (_|⟨b,t⟩) h
    · have := congrArg rise h
      rw [encode_rise,encode_rise] at this
      simp at this; omega
    rw [encode_cons,encode_cons] at h
    have he := congrArg (List.take (block a).length) h
    rw [List.take_left,le_antisymm (block_le h.symm) (block_le h),List.take_left] at he
    have ht := ih (List.append_cancel_left (he ▸ h : block b ++ encode s = block b ++ encode t))
    have hb : Function.Injective bit := by intro x y; cases x <;> cases y <;> simp [bit]
    have ha := DyckWord.ext (List.map_injective_iff.mpr hb
      (List.append_cancel_right (show a.toList.map bit ++ [true] = b.toList.map bit ++ [true] from he)))
    rw [ha,ht]

/-- All sequences of first passages occupying exactly n steps. -/
def forests (n : ℕ) : Finset (List DyckWord) :=
  ((List.finite_length_eq Bool n).preimage encode_inj.injOn).toFinset

@[simp] theorem mem_forests {s : List DyckWord} {n : ℕ} :
    s ∈ forests n ↔ (encode s).length = n := by simp [forests]

/-- The Catalan choices before a last upward step. -/
def bridges (j : ℕ) : Finset DyckWord :=
  Finset.univ.map (Function.Embedding.subtype (fun d : DyckWord => d.semilength = j))

@[simp] theorem mem_bridges {d : DyckWord} {j : ℕ} :
    d ∈ bridges j ↔ d.semilength = j := by simp [bridges]

theorem card_bridges (j : ℕ) : (bridges j).card = catalan j := by
  rw [bridges,Finset.card_map,Finset.card_univ,DyckWord.card_dyckWord_semilength_eq_catalan]

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
