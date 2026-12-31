/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Survival

/-! # Splitting the bridge event by its earliest coordinate -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


local notation "U" => (volume.restrict (Set.Ico (0:ℝ) 1))

theorem first_uniform_integral {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    (∫⁻ y in Set.Ioi t, ENNReal.ofReal ((1-y)^n) ∂U) =
    ENNReal.ofReal ((1-t)^(n+1)/((n:ℝ)+1)) := by
  have he : Set.Ioi t ∩ Set.Ico (0:ℝ) 1 = Set.Ioo t 1 := by
    ext y
    simp only [Set.mem_inter_iff,Set.mem_Ioi,Set.mem_Ico,Set.mem_Ioo]
    have := ht.1
    constructor <;> rintro h <;> exact ⟨h.1,by grind⟩
  rw [Measure.restrict_restrict measurableSet_Ioi,he]
  have hm : IntegrableOn (fun y : ℝ => (1-y)^n) (Set.Ioo t 1) :=
    (show Continuous (fun y : ℝ => (1-y)^n) by fun_prop).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hp : 0 ≤ᵐ[volume.restrict (Set.Ioo t 1)] (fun y : ℝ => (1-y)^n) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact pow_nonneg (sub_nonneg.mpr hy.2.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal hm hp,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.2,
    intervalIntegral.integral_comp_sub_left (fun y : ℝ => y^n),integral_pow]
  simp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem survival_decomp (w : ι → ℤ) (s : Finset ι) (hs : s.Nonempty) (t : ℝ) :
    Measure.pi (fun _ : ι => U) (survivalEvent w s t) =
    ∑ i ∈ s, if w i = -1 ∨ 0 < ∑ j ∈ s, w j then
      ∫⁻ y in Set.Ioi t, Measure.pi (fun _ : ι => U) (survivalEvent w (s.erase i) y) ∂U
      else 0 := by
  let μ := Measure.pi fun _ : ι => U
  let E := fun i : ι => {x : ι → ℝ | t < x i ∧ x ∈ survivalEvent w (s.erase i) (x i)}
  have hm (i) : MeasurableSet (E i) := MeasurableSet.inter
    (measurableSet_lt measurable_const (measurable_pi_apply i))
    (survival_measurable w _ (measurable_pi_apply i))
  have hd : Set.PairwiseDisjoint (↑s) E := by
    intro i hi j hj hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact (hx.2.1 j (Finset.mem_erase.mpr ⟨hij.symm,hj⟩)).not_ge
      (hy.2.1 i (Finset.mem_erase.mpr ⟨hij,hi⟩)).le
  let A := s.filter fun i => w i = -1 ∨ 0 < ∑ j ∈ s, w j
  have he : survivalEvent w s t =ᵐ[μ] (⋃ i ∈ A, E i) := by
    filter_upwards [uniform_locations ι] with x hx
    apply propext
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨ha,hb⟩
      obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image s x hs
      have hl (j) (hj : j ∈ s.erase i) : x i < x j :=
        lt_of_le_of_ne (hmin _ (Finset.mem_erase.mp hj).2)
          (hx.2.ne (Finset.mem_erase.mp hj).1.symm)
      obtain ⟨h₁,h₂⟩ := (survival_erase w hi hl).mp hb
      exact ⟨i,Finset.mem_filter.mpr ⟨hi,h₁⟩,ha i hi,hl,h₂⟩
    rintro ⟨i,hi,ht,hl,hb⟩
    obtain ⟨hi',ha⟩ := Finset.mem_filter.mp hi
    refine ⟨fun j hj => ?_,(survival_erase w hi' hl).mpr ⟨ha,hb⟩⟩
    by_cases h : j = i
    · exact h ▸ ht
    exact ht.trans (hl _ (Finset.mem_erase.mpr ⟨h,hj⟩))
  have hd' : Set.PairwiseDisjoint (↑A) E :=
    fun _ hi _ hj => hd (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
  rw [measure_congr he,measure_biUnion_finset hd' (fun i _ => hm i),← Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [resample_coord i (hm i),← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun y => ?_
  have hh (x : ι → ℝ) :
      Function.update x i y ∈ E i ↔ t < y ∧ x ∈ survivalEvent w (s.erase i) y := by
    simp only [E,Set.mem_ofPred,Function.update_self,survivalEvent,survives]
    refine and_congr_right fun _ => and_congr ?_ ?_
    · exact forall_congr' fun j => forall_congr' fun hj => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hsum : (∑ k ∈ s.erase i, if x j ≤ Function.update x i y k then w k else 0) =
        ∑ k ∈ s.erase i, if x j ≤ x k then w k else 0 := by
      exact Finset.sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    rw [hsum]
  by_cases hy : t < y <;> simp [hh,hy,Set.indicator]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
