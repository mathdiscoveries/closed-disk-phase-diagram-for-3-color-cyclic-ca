/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Definitions

/-! # An algebraic recurrence for orders surviving a level-zero barrier -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


/-- Survival weight with u nonnegative labels, b negative labels and
total d. In the admissible domain, u = 0 forces the empty word. -/
def bridgeFactor (u b d : ℝ) : ℝ :=
  if u = 0 then 1 else (d + (d+b)/u)/(u+1)

theorem bridge_nonneg {u b d : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    0 ≤ bridgeFactor u b d := by
  unfold bridgeFactor
  split <;> positivity

theorem bridge_down {u b d : ℝ} (hu : 0 < u) :
    bridgeFactor u (b-1) (d+1) = bridgeFactor u b d + 1/(u+1) := by
  simp only [bridgeFactor,ite_eq_right hu.ne']
  ring

theorem bridge_other {u b d : ℝ} (hu : 0 < u) (hb : 0 ≤ b) (hd : 1 ≤ d)
    (hle : d+b ≤ u) (w : ℝ) :
    bridgeFactor (u-1) b (d-w) = d/u + (d+b-u*w)/(u*(u-1)) := by
  by_cases he : u = 1
  · have : d = 1 := by linarith
    simp [he,this,bridgeFactor]
  simp only [bridgeFactor,ite_eq_right (sub_ne_zero.mpr he),sub_add_cancel]
  have hn : u - 1 ≠ 0 := sub_ne_zero.mpr he
  field_simp
  ring

theorem bridge_combine {u b d : ℝ} (hu : 0 < u) :
    b * (bridgeFactor u b d + 1/(u+1)) + d = (u+b) * bridgeFactor u b d := by
  simp only [bridgeFactor,ite_eq_right hu.ne']
  field_simp
  ring

variable {ι : Type}

theorem bridge_counts (w : ι → ℤ) (s : Finset ι) (hw : ∀ i, w i ≤ 1) :
    (∑ i ∈ s.filter (fun i => w i ≠ -1), w i) =
      (∑ i ∈ s, w i) + (s.filter (fun i => w i = -1)).card ∧
    (∑ i ∈ s, w i) + (s.filter (fun i => w i = -1)).card ≤
      ((s.filter (fun i => w i ≠ -1)).card : ℤ) := by
  have he := Finset.sum_filter_add_sum_filter_not s (fun i => w i = -1) w
  have hf : (∑ i ∈ s.filter (fun i => w i = -1), w i) =
      -((s.filter (fun i => w i = -1)).card : ℤ) := by
    refine (Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)).trans ?_
    simp
  rw [hf] at he
  have hx : (∑ i ∈ s.filter (fun i => w i ≠ -1), w i) =
      (∑ i ∈ s, w i) + (s.filter (fun i => w i = -1)).card := by
    rw [← he]; ring
  refine ⟨hx,?_⟩
  rw [← hx]
  simpa using Finset.sum_le_sum (s := s.filter (fun i => w i ≠ -1)) (fun i _ => hw i)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
