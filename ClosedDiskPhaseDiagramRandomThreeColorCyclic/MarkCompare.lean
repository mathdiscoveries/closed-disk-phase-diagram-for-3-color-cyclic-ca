/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.MarkUpper
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.MarkCells
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Blocks

/-! # Comparison with the Poisson stopping rule for sites in specified cells -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n] {x : Fin n → Fin 3} {k : Counts}
  {u : Mark k → Fin n} {g : Mark k → ℝ} {L : ℕ}

theorem grid_ones (hl : 0 < L)
    (h : ∀ r : ℕ, r < ⌈(n:ℝ)/L⌉₊ → ∃ j : ℕ, j < L ∧
      x (((r:ℤ)*L+j : ℤ) : Fin n) = 1)
    (a : ℤ) : ∃ j : ℤ, a < j ∧ j ≤ a+(2*L:ℕ) ∧ oriented x j = 1 := by
  have H (b : ℤ) : ∃ c : ℤ, b ≤ c ∧ c < b+2*L ∧ x c = 1 := by
    obtain ⟨r,hr,he⟩ := grid_block n L (NeZero.pos n) hl b
    obtain ⟨j,hj,hc⟩ := h r hr
    obtain ⟨i,hi,he'⟩ := he j hj
    refine ⟨b+i,by omega,by omega,?_⟩
    have heq := congrArg (fun z : ℤ => (z:Fin n)) he'
    simp only [Int.emod_def,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Fin.natCast_self,
      zero_mul,sub_zero] at heq
    rw [heq,hc]
  unfold oriented
  split
  · obtain ⟨c,hc,hc',hx⟩ := H (-a-2*L)
    exact ⟨-c,by omega,by omega,by simpa using hx⟩
  obtain ⟨c,hc,hc',hx⟩ := H (a+1)
  exact ⟨c,by omega,by omega,hx⟩

theorem mark_compare (hn : 3 ≤ n) (hl : 0 < L) (hn' : 2*L ≤ n)
    (h : ∀ r : ℕ, r < ⌈(n:ℝ)/L⌉₊ → ∃ j : ℕ, j < L ∧
      x (((r:ℤ)*L+j : ℤ) : Fin n) = 1)
    (hu : Function.Injective u)
    (he : ∀ j, marked x j ↔ ∃ l, u l = j)
    (hj : ∀ l, jump x (u l) = label k l)
    (hg : ∀ i, g i ∈ Set.Ico (0:ℝ) 1)
    (hc : ∀ i, g i ∈ cell (u i))
    (hs : ∀ i j, (2*(L:ℝ)+3)/n < arc k g i j) :
    |(scaled x).val - (stepSpikeMax k g).val| ≤ (4*(L:ℝ)+2)/n := by
  obtain ⟨hv,hm,hj'⟩ := label_order hu he hj
  have hpos : 0 < (n:ℝ) := by positivity
  have ho := mark_arc_order hg hu hc (fun i j =>
    lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hpos.le) (hs i j))
  have ha := mark_arc hu hc
  have hd := grid_ones hl h
  have hsep : ∀ a b : ℤ, marked (oriented x) a → a < b → b ≤ a+(2*L:ℕ) →
      ¬ marked (oriented x) b := by
    intro a b hma hab hbl hmb
    obtain ⟨i,hi⟩ := (hm _).mp hma
    obtain ⟨j,hj⟩ := (hm _).mp hmb
    have hf := integer_arc (n := n) hab (by omega)
    rw [← hi,← hj] at hf
    have he' : forwardSteps (reading k u i) (reading k u j) ≤ 2*L := by omega
    have hr : (forwardSteps (reading k u i) (reading k u j) : ℝ) ≤ 2*L := by exact_mod_cast he'
    have hl' := (div_lt_iff₀ hpos).mp (hs i j)
    have hu' := (abs_le.mp (ha i j)).1
    field_simp at hu'
    linarith
  have hlow := mark_lower hg hv hm hj' ho ha hd hsep hn
  have hupp := mark_upper hg hv hm hj' ho ha hd hsep hn
  push_cast at hupp
  rw [abs_le]
  have hle : (2:ℝ)/n ≤ (4*(L:ℝ)+2)/n := div_le_div_of_nonneg_right (by linarith) hpos.le
  rw [show (2:ℝ)*(2*L)+2 = 4*L+2 by ring] at hupp
  constructor <;> linarith

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
