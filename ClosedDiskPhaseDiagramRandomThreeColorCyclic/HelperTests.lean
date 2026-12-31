/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Sanity

/-! # Examples for auxiliary constructions in the proofs -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic.Sanity
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

set_option linter.unusedVariables false

theorem wave_zero : wave (fun _ => 0) 0 0 = 0 := by
  obtain ⟨_,_,_,he⟩ := wave_attained (fun _ => 0) 0 0
  exact he

theorem wave_zero_ne : wave (fun _ => 0) 0 0 ≠ 1 := by
  rw [wave_zero]; exact zero_ne_one

theorem turn_at_zero : turn 0 = 1 := turn_zero

theorem turn_at_zero_ne : turn 0 ≠ 0 := by
  rw [turn_at_zero]; exact one_ne_zero

theorem delta_forward : deltaColor 0 1 = 1 := rfl
theorem delta_backward : deltaColor 1 0 ≠ 1 := by norm_num [deltaColor]

theorem drift_red : drift red 0 = 0 := sub_self _
theorem drift_red_ne : drift red 0 ≠ 1 := by rw [drift_red]; exact zero_ne_one

theorem fluctuation_constant : fluctuation red 0 0 = 0 := by
  simp [fluctuation,deltaColor]
theorem fluctuation_constant_ne : fluctuation red 0 0 ≠ 1 := by
  rw [fluctuation_constant]; exact zero_ne_one

theorem variance_constant : localVariance red 0 = 0 := by
  simp [localVariance,red_zero]
theorem variance_constant_ne : localVariance red 0 ≠ 1 := by
  rw [variance_constant]; exact zero_ne_one

theorem observe_first :
    MeasurableSet[observed (0 : Fin 3)] {x : Fin 3 → Fin 3 | x 0 = 0} :=
  observed_eval (le_refl _) (measurableSet_singleton _)

theorem observe_first_ne : observed (0 : Fin 3) ≠ ⊥ := by
  intro he
  have h := observe_first
  rw [he] at h
  rw [MeasurableSpace.measurableSet_bot_iff] at h
  rcases h with h|h
  · have : (fun _ => 0) ∈ {x : Fin 3 → Fin 3 | x 0 = 0} := rfl
    rw [h] at this
    exact this
  · have : (fun _ => 1) ∈ {x : Fin 3 → Fin 3 | x 0 = 0} := h.symm ▸ Set.mem_univ _
    exact one_ne_zero (α := Fin 3) this

theorem variation_empty : variationSum red (n := 3) ∅ (fun _ => 0) = 0 := by
  simp [variationSum]
theorem variation_empty_ne : variationSum red (n := 3) ∅ (fun _ => 0) ≠ 1 := by
  rw [variation_empty]; exact zero_ne_one

theorem include_step :
    signedIn (m := 1) (n := 1) 2 (.inl 0) = .inl 0 := rfl

theorem include_step_ne :
    signedIn (m := 1) (n := 1) 2 (.inl 0) ≠ .inr (.inr 0) := by simp [signedIn]

theorem read_spike :
    readMark (m := 1) (n := 1) 2 (.inr (.inr 1)) = .inr (.inr 1) := rfl

theorem read_spike_ne :
    readMark (m := 1) (n := 1) 2 (.inr (.inr 1)) ≠ .inr (.inr 0) := by
  rw [read_spike]
  simp

theorem pool_nonempty : Nonempty (Pool 0 0) := ⟨.inr (.inr 0)⟩

theorem pool_ne : (Sum.inr (.inr 0) : Pool 0 0) ≠ .inr (.inr 1) := by simp

theorem rank_empty : beforeCount ∅ (fun _ : Fin 1 => 0) 0 = 0 := by
  simp [beforeCount]

theorem rank_empty_ne : beforeCount ∅ (fun _ : Fin 1 => 0) 0 ≠ 1 := by
  rw [rank_empty]; decide

theorem free_position : (fun _ : Fin 1 => (1:ℝ)/2) ∈ spacingRegion ∅ 0 := by
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => by norm_num,by simp⟩

theorem blocked_position : ¬ (fun _ : Fin 1 => (1:ℝ)/2) ∈ spacingRegion ∅ 1 := by
  intro h
  have hh : (1:ℝ) < 1/2 := (h.2.1 0).1
  norm_num at hh

theorem loop_length : forwardSteps (0 : Fin 4) 0 = 4 := by decide

theorem loop_positive : forwardSteps (0 : Fin 4) 0 ≠ 0 := by decide

theorem first_cell : (0 : ℝ) ∈ cell (0 : Fin 4) := by norm_num [cell]

theorem next_cell : ¬ (1:ℝ)/4 ∈ cell (0 : Fin 4) := by norm_num [cell]

theorem marked_site : paint 2 (fun _ : Fin 1 => (0 : Fin 4)) 0 = 2 :=
  (paint_mem (by decide) _ _).mpr ⟨0,rfl⟩

theorem unmarked_site : paint 2 (fun _ : Fin 1 => (0 : Fin 4)) 1 ≠ 2 := by
  simp [paint]


theorem empty_bridge : bridgeFactor 0 0 0 = 1 := by simp [bridgeFactor]

theorem bridge_rejection : bridgeFactor 1 1 0 ≠ 1 := by norm_num [bridgeFactor]

theorem empty_weight : wordWeight (fun _ : Fin 1 => (0:ℤ)) ∅ = 1 := by
  simp [wordWeight,bridgeFactor]

theorem weight_nonzero : wordWeight (fun _ : Fin 1 => (0:ℤ)) ∅ ≠ 0 := by
  rw [empty_weight]; norm_num

theorem positive_word : survives (fun _ : Fin 1 => (1:ℤ)) Finset.univ (fun _ => 1) := by
  simp [survives]

theorem spike_word : ¬ survives (fun _ : Fin 1 => (0:ℤ)) Finset.univ (fun _ => 1) := by
  simp [survives]

theorem after_cut : (fun _ : Fin 1 => (1:ℝ)) ∈
    survivalEvent (fun _ => (1:ℤ)) Finset.univ 0 := by
  exact ⟨fun _ _ => zero_lt_one,positive_word⟩

theorem at_cut : ¬ (fun _ : Fin 1 => (1:ℝ)) ∈
    survivalEvent (fun _ => (1:ℤ)) Finset.univ 1 := by
  exact fun h => (lt_irrefl (1:ℝ)) (h.1 0 (Finset.mem_univ _))

theorem signed_end : startEnd (-1) 1 := by norm_num [startEnd]
theorem forbidden_end : ¬ startEnd (-1) 0 := by norm_num [startEnd]

local notation "Two" => ((0,0,2) : Counts)
local notation "P₀" => (Sum.inr (Sum.inr 0) : Mark Two)
local notation "P₁" => (Sum.inr (Sum.inr 1) : Mark Two)
local notation "J₁" => (⟨P₁,by decide⟩ : {i // i ≠ P₀})

theorem double_end : canEnd Two P₀ P₁ := by simp [canEnd,sign]
theorem no_down_end : ¬ canEnd (1,1,0) (.inl 0) (.inr (.inl 0)) := by
  simp [canEnd,sign]

theorem vacant_cut : clearCut (0 : Fin 1) 1 (fun _ => 0) :=
  ⟨fun i hi => (hi (Subsingleton.elim _ _)).elim,
    fun i _ hi => (hi (Subsingleton.elim _ _)).elim⟩

theorem crowded_cut : ¬ clearCut (0 : Fin 2) 1 (fun _ => 0) := by
  intro h
  have := (h.1 1 (by decide)).1
  norm_num at this

theorem two_empty (j : {i // i ≠ P₀}) : active P₀ j = ∅ := by
  have hj : j = J₁ := by
    rcases j with ⟨i,hi⟩
    rcases i with i|i|i
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    fin_cases i
    · exact (hi rfl).elim
    · rfl
  subst j
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨i,hi⟩ h
  have hn := (Finset.mem_filter.mp h).2.1
  rcases i with i|i|i
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  fin_cases i
  · exact hi rfl
  · exact hn rfl

theorem end_excluded : J₁ ∉ active P₀ J₁ := by rw [two_empty]; simp

theorem pair_ok : (fun _ => (0:ℝ)) ∈ pairOrders P₀ J₁ := by
  unfold pairOrders
  rw [two_empty J₁]
  simp [survives,startEnd,sign]

theorem pair_wrong : ¬ (fun _ => (0:ℝ)) ∈ pairOrders
    (k := (1,1,0)) (.inl 0) ⟨.inr (.inl 0),by decide⟩ := by
  simp [pairOrders,startEnd,sign]

theorem lower_ok (y : {i // i ≠ P₀} → ℝ) : y ∈ cutOrders P₀ J₁ false 1 := by
  constructor
  · unfold pairOrders
    rw [two_empty J₁]
    simp [survives,startEnd,sign]
  have hh (i : {i // i ≠ P₀}) (hi : i ≠ J₁) : False := by
    have hm : i ∈ active P₀ J₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hi,.inl (by simp [sign])⟩
    rw [two_empty J₁] at hm
    exact Finset.notMem_empty i hm
  exact ⟨fun i hi => (hh i hi).elim,fun i _ hi => (hh i hi).elim⟩

theorem lower_wrong : ¬ (fun _ => (0:ℝ)) ∈ cutOrders
    (k := (1,1,0)) (.inl 0) ⟨.inr (.inl 0),by decide⟩ false 1 :=
  fun h => pair_wrong h.1

theorem pair_event_ok : (fun _ => (0:ℝ)) ∈ pairEvent P₀ J₁ false 1 :=
  ⟨by simp [arc],lower_ok _⟩

theorem pair_event_wrong : ¬ (fun _ => (0:ℝ)) ∈ pairEvent P₀ J₁ false 0 := by
  intro h
  have := h.1
  simp [arc] at this

theorem weight_two : pairWeight Two 0 0 = 1 := by
  norm_num [pairWeight,startEnd,bridgeFactor]
theorem weight_wrong : pairWeight Two 1 1 ≠ 1 := by
  norm_num [pairWeight,startEnd]

theorem count_empty : countMass 0 0 (0,0,0) = 1 := by
  simp [countMass,poissonMeasure_real_singleton]
theorem count_impossible : countMass 0 0 (1,0,0) ≠ 1 := by
  simp [countMass,poissonMeasure_real_singleton]

theorem coefficient_empty : nearCoefficient (0,0,0) = 0 := by simp [nearCoefficient]
theorem coefficient_empty_ne : nearCoefficient (0,0,0) ≠ 1 := by
  rw [coefficient_empty]; norm_num

theorem level_start : level ![0,1,2] 0 = 0 := by simp [level]
theorem level_rise : level ![0,1,2] 1 ≠ 0 := by decide

theorem quad_first : quad (k := 0) 0 0 = 0 := by decide
theorem quad_second : quad (k := 0) 1 0 ≠ 0 := by decide

theorem circuit_forward : ![0,1,2,0] ∈ circuits 0 := by
  exact Set.mem_insert _ _
theorem circuit_short : ![0,1,0,0] ∉ circuits 0 := by
  simp only [circuits,Set.mem_insert_iff,Set.mem_singleton_iff]
  decide

theorem frame_zero : frame (k := 0) 0 (fun _ => 0) := ⟨rfl,rfl⟩
theorem frame_one : ¬ frame (k := 0) 1 (fun _ => 0) :=
  fun h => (by decide : (0:Fin 3) ≠ 1) (congrFun h.1 0)

theorem flip_middle : flipQuad (k := 0) 0 1 = 2 := by decide
theorem flip_moves : flipQuad (k := 0) 0 1 ≠ 1 := by decide

theorem descent : downLoop 0 ![0,2,1,0] := by unfold downLoop; decide
theorem ascent : ¬ downLoop 0 ![0,1,2,0] := by unfold downLoop; decide

theorem singleton_peak : excess ![0] = 0 := by
  obtain ⟨i,hi⟩ := (peak_bounds ![0]).2
  rw [hi,Subsingleton.elim i 0]
  decide
theorem singleton_peak_ne : excess ![0] ≠ 1 := by rw [singleton_peak]; decide

theorem five_start : fiveSites (m := 2) (n := 10) le_rfl 0 0 = 0 := by decide
theorem five_reverse : fiveSites (m := 2) (n := 10) le_rfl 4 0 ≠ 8 := by decide

theorem offset_high : offset ![1,2,0] 1 = 2 := by decide
theorem offset_low : offset ![0,2,1] 1 ≠ 2 := by decide
theorem jump_plus : jump ![1,2,0] 1 = 1 := by decide
theorem jump_minus : jump ![0,2,1] 1 ≠ 1 := by decide
theorem marked_spike : marked ![1,2,1] 1 := by unfold marked; decide
theorem unmarked_two : ¬ marked ![0,2,0] 1 := by unfold marked; decide
theorem base_flat : baseHeight (fun _ : Fin 3 => 0) 0 = 0 := by
  rw [baseHeight,height_flat]; simp [offset,oriented]
theorem base_flat_ne : baseHeight (fun _ : Fin 3 => 0) 0 ≠ 1 := by rw [base_flat]; decide
theorem label_spike : label Two P₀ = 0 := rfl
theorem label_spike_ne : label Two P₀ ≠ 1 := by decide
theorem reading_site : reading Two (fun _ => (1 : Fin 3)) P₀ = 1 := by decide
theorem reading_site_ne : reading Two (fun _ => (1 : Fin 3)) P₀ ≠ 2 := by decide
theorem window_center : window (1 : Fin 3) 1 = 1 := by decide
theorem window_other : window (1 : Fin 3) 0 ≠ 1 := by decide
theorem preset_spike : preset Two P₀ 1 = 2 := by decide
theorem preset_spike_ne : preset Two P₀ 0 ≠ 2 := by decide
theorem no_marks : markedCounts (fun _ : Fin 3 => 0) = (0,0,0) := by
  simp [markedCounts,marked]
theorem no_marks_ne : markedCounts (fun _ : Fin 3 => 0) ≠ Two := by rw [no_marks]; decide
theorem grid_empty : (fun _ : Fin 3 => 0) ∈ gridMiss 1 := by
  intro h
  obtain ⟨_,_,he⟩ := h 0 (Nat.ceil_pos.mpr (by norm_num))
  exact zero_ne_one he
theorem grid_full : (fun _ : Fin 3 => 1) ∉ gridMiss 1 :=
  fun h => h fun _ _ => ⟨0,Nat.zero_lt_one,rfl⟩

theorem trial_empty : (fun _ => 0) ∈ trial 0 :=
  fun _ _ _ _ _ _ => Nat.zero_le _

theorem trial_flat : (fun _ => 0) ∉ trial 1 := by
  intro h
  have hu := h 5 (by decide) le_rfl (fun _ => 0) (fun _ => rfl)
  simp [tau_flat] at hu

open Fin.CommRing

theorem tilt_first : tilted 1 (fun _ => 0) 1 = -1 := by norm_num [tilted]
theorem tilt_nonzero : tilted 1 (fun _ => 0) 1 ≠ 0 := by rw [tilt_first]; decide

theorem adjacent_run : runEnd (fun _ : Fin 3 => 0) 0 1 :=
  ⟨rfl,by decide,rfl,by intros; omega⟩
theorem empty_run : ¬ runEnd (fun _ : Fin 3 => 0) 0 0 := fun h => lt_irrefl _ h.2.1
theorem swap_flat : runSwap (fun _ : Fin 3 => 0) 0 1 2 0 = 0 := by
  unfold runSwap
  split <;> rfl
theorem swap_flat_ne : runSwap (fun _ : Fin 3 => 0) 0 1 2 0 ≠ 1 := by rw [swap_flat]; decide
theorem run_unit : runLength (fun _ : Fin 3 => 0) 0 = 1 := length_eq adjacent_run
theorem run_nonzero : runLength (fun _ : Fin 3 => 0) 0 ≠ 0 := by rw [run_unit]; decide
theorem code_flat : runCode ∅ (fun _ : Fin 3 => 0) 0 = 0 := by simp [runCode,run_unit]
theorem code_flat_ne : runCode ∅ (fun _ : Fin 3 => 0) 0 ≠ 1 := by rw [code_flat]; decide
theorem no_active : activeSites (fun _ : Fin 3 => 0) = ∅ := by simp [activeSites]
theorem some_active : activeSites (fun _ : Fin 3 => 1) ≠ ∅ := by simp [activeSites,Finset.univ_nonempty.ne_empty]
theorem no_sample : sampleCount red ∅ (fun _ : Fin 3 => 1) = 0 := by simp [sampleCount]
theorem no_sample_ne : sampleCount red ∅ (fun _ : Fin 3 => 1) ≠ 1 := by rw [no_sample]; norm_num
theorem empty_prefix : prefixSites 3 0 = ∅ := by simp [prefixSites]
theorem full_prefix : prefixSites 3 3 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
  ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by decide⟩⟩
theorem clock_start : siteClock ((OrderIso.refl (Fin 3)).toOrderEmbedding) 0 = 0 := by simp [siteClock]
theorem clock_after : siteClock ((OrderIso.refl (Fin 3)).toOrderEmbedding) 1 ≠ 0 := by
  rw [← clock_start]; exact (clock_strict _).injective.ne (by decide)
theorem walk_begin : walkPath (fun _ : Fin 3 => 1) 0 = 0 := by simp [walkPath]
theorem walk_later : walkPath (fun _ : Fin 3 => 1) 1 ≠ 0 := by
  have h := walk_step (fun _ : Fin 3 => 1) 0
  rw [walk_begin] at h
  simp only [zero_add,sub_zero] at h
  rw [h]; decide
theorem increment_up : increments ![true] 0 = 1 := rfl
theorem increment_down : increments ![false] 0 ≠ 1 := by simp [increments]
theorem pattern_up : (fun _ => 1) ∈
    signedPattern (S := (Finset.univ : Finset (Fin 1))) (m := 1) (by simp) ![true] := by
  exact ⟨by simp [activeSites],fun i => by rw [Subsingleton.elim i 0]; rfl⟩
theorem pattern_flat : (fun _ => 0) ∉
    signedPattern (S := (Finset.univ : Finset (Fin 1))) (m := 1) (by simp) ![true] := by
  intro h
  simpa [activeSites] using h.1
theorem forced_up : ![true] ∈ forcingWords 1 0 Set.univ := by
  simp [forcingWords,increment_up]
theorem forced_down : ![false] ∉ forcingWords 1 0 Set.univ := by
  simp [forcingWords,increments]

open Ladder

theorem opening : bit DyckStep.U = false := rfl
theorem closing : bit DyckStep.D ≠ false := by decide
theorem one_rise : rise [true] = 1 := rfl
theorem no_rise : rise [] ≠ 1 := by decide
theorem short_block : block 0 = [true] := rfl
theorem short_nonempty : block 0 ≠ [] := by simp [short_block]
theorem empty_code : encode [] = [] := rfl
theorem empty_ne : encode [] ≠ [true] := by simp [empty_code]
theorem empty_forest : [] ∈ forests 0 := mem_forests.mpr rfl
theorem empty_too_short : [] ∉ forests 1 := by simp [empty_code]
theorem zero_bridge : 0 ∈ bridges 0 := mem_bridges.mpr rfl
theorem zero_too_short : 0 ∉ bridges 1 := by simp
theorem first_empty : firstSize [] = 0 := rfl
theorem first_empty_ne : firstSize [] ≠ 1 := by rw [first_empty]; decide
theorem factor_unit : factor 0 1 = 1 := by norm_num [factor]
theorem factor_unit_ne : factor 0 1 ≠ 0 := by rw [factor_unit]; norm_num
theorem empty_pool : pool 1 1 (fun _ => False) = 0 := by simp [pool]
theorem available_pool : pool 1 1 (fun _ => True) ≠ 0 := by
  have h := (total_parity 0).1
  norm_num at h
  rw [h]; norm_num
theorem central_one : central 0 = 1 := by simp [central]
theorem central_ne : central 0 ≠ 0 := (central_pos _).ne'
theorem coeff_half : coeff 0 = 1/2 := coeff_zero
theorem coeff_ne : coeff 0 ≠ 0 := (coeff_pos _).ne'
theorem scale_zero : scale 0 0 = 0 := by simp [scale]
theorem scale_ne : scale 0 0 ≠ 1 := by rw [scale_zero]; norm_num
theorem total_zero : total 0 0 = 0 := by simp [total,scale_zero]
theorem total_ne : total 0 0 ≠ 1 := by rw [total_zero]; norm_num
theorem screen_all : screen Set.univ 0 0 0 0 [] := fun _ _ _ _ => Set.mem_univ _
theorem screen_none : ¬ screen ∅ 0 0 0 0 [] := by
  intro h
  exact h 0 (by simp) (by simp) (Or.inl (by simp))
theorem pass : success Set.univ 1 0 0 0 0 (fun _ => 0) := by simp [success]
theorem fail : ¬ success Set.univ 0 0 0 0 0 (fun _ => 0) := by simp [success]
theorem reads_nil : reads (fun _ => 0) 0 [] := by simp [reads,rise]
theorem reads_ne : ¬ reads (fun _ => 0) 0 [true] := by
  intro h
  simpa [one_rise] using h 1 le_rfl
theorem rotated : rotateBits 1 [true] 0 0 = true := rfl
theorem rotated_ne : rotateBits 1 [true] 0 0 ≠ false := by rw [rotated]; decide

end ClosedDiskPhaseDiagramRandomThreeColorCyclic.Sanity
