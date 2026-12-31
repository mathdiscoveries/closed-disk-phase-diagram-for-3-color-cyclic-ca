/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.EmptyBlock

/-! # A vanishing mesh on which all blocks see color one -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


open Fin.CommRing
/-- Failure of color one to hit every block of the specified grid. -/
def gridMiss {n : ℕ} [NeZero n] (L : ℕ) : Set (Fin n → Fin 3) :=
  {x | ¬ ∀ r : ℕ, r < ⌈(n:ℝ)/L⌉₊ → ∃ j : ℕ, j < L ∧
    x (((r:ℤ)*L+j : ℤ) : Fin n) = 1}

theorem fine_grid {f : ℕ → ℕ} [∀ i, NeZero (f i)] {p : ℕ → ColorProbTriple}
    (hf : Tendsto f atTop atTop)
    (hp : Tendsto (fun i => (f i:ℝ)*(p i).val 1) atTop atTop) :
    ∃ L : ℕ → ℕ, (∀ᶠ i in atTop, 0 < L i ∧ 2*L i ≤ f i) ∧
      Tendsto (fun i => (L i:ℝ)/f i) atTop (𝓝 0) ∧
      Tendsto (fun i => (iidColors (f i) (p i)).toMeasure (gridMiss (L i))) atTop (𝓝 0) := by
  let e (k : ℕ) : ℝ := 1/(k+1:ℝ)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he' (k) : 0 < e k := by unfold e; positivity
  let P (i k : ℕ) := ∃ L : ℕ, (0 < L ∧ 2*L ≤ f i) ∧ (L:ℝ)/f i ≤ e k ∧
    (iidColors (f i) (p i)).toMeasure (gridMiss L) ≤ ENNReal.ofReal (e k)
  have h (k : ℕ) : ∀ᶠ i in atTop, P i k := by
    let ε := e k / 3
    have hε : ε ∈ Set.Ioo (0:ℝ) (1/2) := by
      have h₁ : e k ≤ 1 := (div_le_one (by positivity : (0:ℝ) < k+1)).mpr (by simp)
      exact ⟨div_pos (he' _) (by norm_num),by unfold ε; linarith⟩
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hf).const_mul_atTop hε.1
    filter_upwards [hf.eventually (eventually_ge_atTop 3),ht.eventually (eventually_ge_atTop 4),
      (empty_vanish hε.1 hp).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (he' k)))] with i hn hh hd
    change 4 ≤ ε*(f i:ℝ) at hh
    have hl : 1 ≤ ⌊ε*f i/2⌋₊ := Nat.le_floor (by norm_num; linarith)
    refine ⟨_,⟨hl,(cyclic_block_cover _ hn ε hε hl).2.2.1.le⟩,?_,
      (empty_bound (p i) 1 hn hε hh).trans hd.le⟩
    apply (div_le_iff₀ (by positivity : 0 < (f i:ℝ))).mpr
    refine (Nat.floor_le (by have := hε.1; positivity : 0 ≤ ε*f i/2)).trans ?_
    unfold ε at *
    linarith
  let g (i : ℕ) := Nat.findGreatest (P i) i
  have hg : Tendsto g atTop atTop := tendsto_atTop.2 fun k =>
    ((eventually_ge_atTop k).and (h k)).mono fun _ hi => Nat.le_findGreatest hi.1 hi.2
  have hP : ∀ᶠ i in atTop, P i (g i) :=
    (h 0).mono fun i hi => Nat.findGreatest_spec (Nat.zero_le _) hi
  let L (i : ℕ) := if h : P i (g i) then h.choose else 0
  have hs : ∀ᶠ i in atTop, (0 < L i ∧ 2*L i ≤ f i) ∧ (L i:ℝ)/f i ≤ e (g i) ∧
      (iidColors (f i) (p i)).toMeasure (gridMiss (L i)) ≤ ENNReal.ofReal (e (g i)) := by
    filter_upwards [hP] with i hi
    simp only [L,dite_eq_left hi]
    exact hi.choose_spec
  refine ⟨L,hs.mono fun _ hi => hi.1,squeeze_zero' (.of_forall fun _ => by positivity)
    (hs.mono fun _ hi => hi.2.1) (he.comp hg),?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _
    (.of_forall fun _ => bot_le) (hs.mono fun _ hi => hi.2.2)
  simpa using ENNReal.tendsto_ofReal (he.comp hg)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
