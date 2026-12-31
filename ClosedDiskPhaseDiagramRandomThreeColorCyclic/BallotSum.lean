/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Ballot

/-! # Averaging the bridge weights over the first label -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


variable {ι : Type} [DecidableEq ι]

/-- The weight of the residual labels, using the split at sign −1. -/
def wordWeight (w : ι → ℤ) (s : Finset ι) : ℝ :=
  bridgeFactor (s.filter (fun i => w i ≠ -1)).card (s.filter (fun i => w i = -1)).card
    (∑ i ∈ s, w i : ℤ)

omit [DecidableEq ι] in
theorem word_nonneg (w : ι → ℤ) (s : Finset ι) (hd : 0 ≤ ∑ i ∈ s, w i) :
    0 ≤ wordWeight w s :=
  bridge_nonneg (by positivity) (by positivity) (by exact_mod_cast hd)

theorem erase_total (w : ι → ℤ) (hw : ∀ i, w i ≤ 1) (s : Finset ι)
    (hd : 0 ≤ ∑ i ∈ s, w i) {i : ι} (hi : i ∈ s)
    (h : w i = -1 ∨ 0 < ∑ j ∈ s, w j) : 0 ≤ ∑ j ∈ s.erase i, w j := by
  have := Finset.sum_erase_add s w hi
  specialize hw i
  omega

theorem word_recurrence (w : ι → ℤ) (hw : ∀ i, w i ≤ 1) (s : Finset ι)
    (hs : s.Nonempty) (hd : 0 ≤ ∑ i ∈ s, w i) :
    (∑ i ∈ s, if w i = -1 ∨ 0 < ∑ j ∈ s, w j then wordWeight w (s.erase i) else 0) =
      s.card * wordWeight w s := by
  let D := s.filter (fun i => w i = -1)
  let A := s.filter (fun i => w i ≠ -1)
  let d := ∑ i ∈ s, w i
  let b := (D.card:ℝ)
  let u := (A.card:ℝ)
  have hc : D.card + A.card = s.card := Finset.card_filter_add_card_filter_not (s := s) (fun i => w i = -1)
  obtain ⟨he,hl⟩ := bridge_counts w s hw
  change (∑ i ∈ A, w i) = d + D.card at he
  change d + (D.card:ℤ) ≤ A.card at hl
  have hh := Finset.card_pos.mpr hs
  have hu : 0 < u := by
    have h : 0 < A.card := by unfold d at hl; omega
    unfold u; exact_mod_cast h
  have hb : 0 ≤ b := by unfold b; positivity
  let f := fun i => if w i = -1 ∨ 0 < d then wordWeight w (s.erase i) else 0
  have hD : ∑ i ∈ D, f i = b * (bridgeFactor u b d + 1/(u+1)) := by
    rw [← bridge_down hu]
    unfold b
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨his,hwi⟩ := Finset.mem_filter.mp hi
    have hia : i ∉ A := by simp [A,hwi]
    have ht : ∑ j ∈ s.erase i, w j = d + 1 := by
      have := Finset.sum_erase_add s w his
      unfold d
      omega
    unfold f wordWeight
    rw [ite_eq_left (.inl hwi),Finset.filter_erase,Finset.filter_erase,
      Finset.erase_eq_of_notMem hia, Finset.card_erase_of_mem hi, ht,
      Nat.cast_sub (Finset.card_pos.mpr ⟨i,hi⟩),Nat.cast_one,Int.cast_add,Int.cast_one]
  have hA : ∑ i ∈ A, f i = d := by
    by_cases h : 0 < d
    swap
    · have hd' : d = 0 := by unfold d at *; omega
      rw [hd',Int.cast_zero]
      exact Finset.sum_eq_zero fun i hi =>
        ite_eq_right (not_or.mpr ⟨(Finset.mem_filter.mp hi).2,h⟩)
    have hf : (∑ i ∈ A, f i) =
        ∑ i ∈ A, ((d:ℝ)/u + (d+b-u*w i)/(u*(u-1))) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨his,hwi⟩ := Finset.mem_filter.mp hi
      have hid : i ∉ D := by simp [D,hwi]
      have ht : ∑ j ∈ s.erase i, w j = d - w i := by
        exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ his)
      unfold f wordWeight
      rw [ite_eq_left (.inr h),Finset.filter_erase,Finset.filter_erase,
        Finset.card_erase_of_mem hi,Finset.erase_eq_of_notMem hid,ht,
        Nat.cast_sub (Finset.card_pos.mpr ⟨i,hi⟩),Nat.cast_one,Int.cast_sub]
      exact bridge_other hu hb (by exact_mod_cast h) (by unfold b u; exact_mod_cast hl) _
    have he' : (∑ i ∈ A, (w i:ℝ)) = d + b := by unfold b; exact_mod_cast he
    rw [hf, Finset.sum_add_distrib,Finset.sum_const, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.mul_sum,he',Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
    change u * ((d:ℝ)/u) + (u * (d+b) - u * (d+b))/(u*(u-1)) = _
    rw [sub_self,zero_div,add_zero,mul_div_cancel₀ _ hu.ne']
  change ∑ i ∈ s, f i = _
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => w i = -1) f,hD,hA,
    bridge_combine hu,← hc,Nat.cast_add,add_comm (D.card:ℝ)]
  rfl

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
