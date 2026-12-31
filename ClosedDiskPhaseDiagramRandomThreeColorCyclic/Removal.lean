/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PairSum

/-! # Removing one mark from each contributing count triple -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

variable (k : Counts)
local notation "U" => (volume.restrict (Set.Ico (0:ℝ) 1))
local notation "D" => (Σ p : Mark k, {i // i ≠ p})
local notation "volMark" => (Measure.pi (fun _ : Mark k => U))

theorem one_real (i q : ℕ) :
    (fun i j q : ℕ => (conditionalLaw (i,j,q)).toMeasure.real {1}) i i (q+1) = ((q:ℝ)+1)*bridgeFactor ((i:ℝ)+q) i 0 := by
  dsimp only
  rw [measureReal_def,fixed_one_mass,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (bridge_nonneg (by positivity) (by positivity) le_rfl)]
  rw [ENNReal.toReal_natCast,Nat.cast_add,Nat.cast_one]

theorem remove_spike (i j q : ℕ) :
    (q:ℝ) * (fun i j q : ℕ => (conditionalLaw (i,j,q)).toMeasure.real {1}) i j (q-1) =
      if i = j then (q:ℝ)*(q-1)*bridgeFactor ((i:ℝ)+(q-2)) i 0 else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    match q with
    | 0 => simp
    | 1 =>
      simp [measureReal_def,conditional_one_zero (i,i,0) rfl]
    | q+2 =>
      rw [show q+2-1=q+1 by omega,one_real]
      push_cast
      ring_nf
  dsimp only
  rw [ite_eq_right h,measureReal_def,off_diagonal_zero (Ne.symm h)]
  simp

theorem remove_pos (i j q : ℕ) :
    (i:ℝ)*(fun i j q : ℕ => (conditionalLaw (i,j,q)).toMeasure.real {1}) (i-1) j q =
      if i = j+1 then (q:ℝ)*i*bridgeFactor ((i:ℝ)+(q-2)) j 0 else 0 := by
  cases i with
  | zero => simp
  | succ i =>
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl,Nat.add_sub_cancel]
      cases q with
      | zero => simp [measureReal_def,conditional_one_zero (i,i,0) rfl]
      | succ q => rw [one_real]; push_cast; ring_nf
    simp [h,measureReal_def,off_diagonal_zero (Ne.symm h)]

theorem remove_neg (i j q : ℕ) :
    (j:ℝ)*(fun i j q : ℕ => (conditionalLaw (i,j,q)).toMeasure.real {1}) i (j-1) q =
      if j = i+1 then (q:ℝ)*j*bridgeFactor ((j:ℝ)+(q-2)) i 0 else 0 := by
  rw [← remove_pos]
  by_cases h : j-1 = i
  · rw [h]
  simp [measureReal_def,off_diagonal_zero h,off_diagonal_zero (Ne.symm h)]

/-- Fixed-count coefficient expressed using the full-turn masses at smaller counts. -/
def nearCoefficient (k : Counts) : ℝ :=
  (if k.1 = k.2.1 then (k.1:ℝ) else 0) +
    k.1 * (fun i j q : ℕ => (conditionalLaw (i,j,q)).toMeasure.real {1}) (k.1-1) k.2.1 k.2.2 +
    k.2.1 * (fun i j q : ℕ => (conditionalLaw (i,j,q)).toMeasure.real {1}) k.1 (k.2.1-1) k.2.2 +
    k.2.2 * (fun i j q : ℕ => (conditionalLaw (i,j,q)).toMeasure.real {1}) k.1 k.2.1 (k.2.2-1)

theorem fixed_coefficient :
    Tendsto (fun ε => (conditionalLaw k).toMeasure.real ({t : TimePoint | 1-ε < t.val ∧ t.val < 1}) / ε) (𝓝[>] (0:ℝ))
      (𝓝 (nearCoefficient k)) := by
  have h := fixed_density k
  simp_rw [pair_probability] at h
  rw [eligible_sum] at h
  convert! h using 2
  simp only [nearCoefficient,remove_pos,remove_neg,remove_spike]
  rcases le_total k.1 k.2.1 with h'|h'
  · rw [max_eq_right h',min_eq_left h']
    split_ifs <;> try omega
    all_goals
      first
      | solve | ring
      | rw [show k.1 = k.2.1 by omega]; ring
  rw [max_eq_left h',min_eq_right h']
  split_ifs <;> try omega
  all_goals first | solve | ring | rw [show k.1 = k.2.1 by omega]; ring

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
