/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BinaryGap
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Cells
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Interior

/-! # The maximal gap after discretizing the spike positions -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


open Fin.CommRing
variable {n m : ℕ} {ι : Type}

/-- Place a rare color on the occupied sites and zero elsewhere. -/
def paint (a : Fin 3) (u : ι → Fin n) (j : Fin n) : Fin 3 :=
  if j ∈ Set.range u then a else 0

theorem paint_mem {a : Fin 3} (ha : a ≠ 0) (u : ι → Fin n) (j : Fin n) :
    paint a u j = a ↔ ∃ i, u i = j := by
  simp [paint,Ne.symm ha,Set.mem_range]

variable [NeZero n]

theorem paint_gap (hn : 3 ≤ n) {g : Mark (0,0,m) → ℝ} {u : Mark (0,0,m) → Fin n}
    (hg : ∀ i, g i ∈ Set.Ico (0:ℝ) 1)
    (hu : ∀ i, g i ∈ cell (u i)) (hi : Function.Injective u) :
    |(scaled (paint 1 u)).val - (stepSpikeMax (0,0,m) g).val| ≤ 2/n := by
  let k : Counts := (0,0,m)
  let x := paint 1 u
  have hx (j) : x j = 0 ∨ x j = 0+1 := by unfold x paint; split <;> simp
  have he (j) : x j = 0+1 ↔ ∃ i, u i = j := by simp [x,paint_mem one_ne_zero]
  have hn' : 0 < (n:ℝ) := by positivity
  by_cases hm : Nonempty (Mark k)
  swap
  · have hf (j) : x j = 0 := ite_eq_right (fun h => hm ⟨h.choose⟩)
    have ht : stepSpikeMax k g = 0 :=
      bot_unique (iSup_le (fun i => (hm ⟨i⟩).elim))
    change |(scaled x).val - (stepSpikeMax k g).val| ≤ _
    rw [ht,scaled,constant_tau hf]
    simp [Set.projIcc]
    positivity
  have hh : ∃ j, x j = 0+1 := ⟨u hm.some, (he _).mpr ⟨_,rfl⟩⟩
  let d := fun i j => Set.projIcc 0 1 time_order (arc k g i j)
  have hd (i j) : (d i j).val = arc k g i j := by
    exact max_eq_right ((arc_bounds hg i j).1.le.trans (min_eq_right (arc_bounds hg i j).2).ge) |>.trans (min_eq_right (arc_bounds hg i j).2)
  have ht : stepSpikeMax (0,0,m) g = ⨆ i, ⨅ j, d i j := by
    simp [stepSpikeMax,only_spike,balance,d,k]
  have hs := gap_scale hn x
  rw [ht,abs_le]
  constructor
  · obtain ⟨i,hh'⟩ := max_attained (fun i => ⨅ j, d i j)
    obtain ⟨v,hv,hb⟩ := next_high hx (u i) ((he _).mpr ⟨_,rfl⟩)
    obtain ⟨j,rfl⟩ := (he v).mp hv
    rw [← hh']
    have hle : (⨅ j, d i j).val ≤ (d i j).val := iInf_le (d i) j
    rw [hd] at hle
    have hdiv := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hb) hn'.le
    change -(2/(n:ℝ)) ≤ (scaled x).val - _
    rw [show (2:ℝ)/n = 1/n + 1/n by ring]
    linarith! [(abs_le.mp (cell_arc hu hi i j)).1,hs.2]
  obtain ⟨v,hv,hb⟩ := far_high hx hh
  obtain ⟨i,rfl⟩ := (he v).mp hv
  obtain ⟨j,hj⟩ := min_attained (d i)
  have hle : (d i j).val ≤ (⨆ i, ⨅ j, d i j).val := by rw [hj]; exact le_iSup (fun i => ⨅ j, d i j) i
  rw [hd] at hle
  have hdiv := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
    (hb (u j) ((he _).mpr ⟨_,rfl⟩))) hn'.le
  change (scaled x).val - _ ≤ 2/(n:ℝ)
  rw [show (2:ℝ)/n = 1/n + 1/n by ring]
  linarith! [(abs_le.mp (cell_arc hu hi i j)).2,hs.1,one_div_pos.mpr hn']

theorem paint_low (hn : 3 ≤ n) {u : ι → Fin n}
    (hs : ∀ i j, i ≠ j → (u i).val + 1 < (u j).val ∨ (u j).val + 1 < (u i).val) :
    |(scaled (paint 2 u)).val - 0| ≤ 2/n := by
  let x := paint 2 u
  have hz (i : Fin n) (h : i ∉ Set.range u) : x i = 0 := ite_eq_right h
  have ha (i : ι) (k : Fin n)
      (h : (u i).val + 1 = k.val ∨ k.val + 1 = (u i).val) : x k = 0 := by
    apply hz
    rintro ⟨j,rfl⟩
    by_cases he : i = j
    · subst j; omega
    specialize hs i j he
    omega
  have he : step x = fun _ => 0 := by
    funext k
    by_cases hk : k ∈ Set.range u
    · obtain ⟨i,rfl⟩ := hk
      have hx : x (u i) = 2 := ite_eq_left (Set.mem_range_self i)
      have h : x (u i - 1) = 0 ∨ x (u i + 1) = 0 := by
        by_cases hi : (u i).val + 1 < n
        · exact .inr (ha i _ (.inl (Fin.val_add_one_of_lt' hi).symm))
        let v : Fin n := ⟨(u i).val-1, by omega⟩
        have hv : v.val + 1 = (u i).val := by dsimp [v]; omega
        have hv' : u i - 1 = v := sub_eq_iff_eq_add.mpr
          (Fin.ext (hv.symm.trans (Fin.val_add_one_of_lt' (by omega : v.val + 1 < n)).symm))
        rw [hv']
        exact .inl (ha i _ (.inr hv))
      change step x (u i) = 0
      rw [step,hx,show (2:Fin 3)+1 = 0 by decide,ite_eq_left h]
    have h (j : Fin n) : x j ≠ 1 := by unfold x paint; split <;> decide
    simp [step,hz _ hk,h]
  have ht : tau x ≤ 1 := by
    apply Nat.sInf_le
    refine ⟨1,one_pos,?_⟩
    change step (step x) = step x
    rw [he]
    funext i
    simp [step]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hv⟩ := deterministic_transient n hn x
  rw [sub_zero,abs_of_nonneg (scaled _).property.1,hv]
  exact div_le_div_of_nonneg_right (by linarith [show (tau x : ℝ) ≤ 1 by exact_mod_cast ht])
    (by positivity)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
