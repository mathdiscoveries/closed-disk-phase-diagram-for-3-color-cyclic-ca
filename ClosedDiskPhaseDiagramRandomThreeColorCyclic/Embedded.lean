/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ClockBound
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SignWalk

/-! # Bounds for positive winding in terms of an ordered word of signs -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n m : ℕ} [NeZero n] [NeZero m]

theorem embedded_bounds (hn : 3 ≤ n) {p : ColorProbTriple} {x : Fin n → Fin 3}
    {ε : ℝ} (hc : ∀ j ≤ n,
      |sampleCount p (prefixSites n j) (runCode Finset.univ x) - (j:ℝ)/n| < 2*ε)
    (hs : (activeSites (runCode Finset.univ x)).card = m)
    (y : Fin m → ℤ)
    (hy : ∀ i, runCode Finset.univ x
      ((activeSites (runCode Finset.univ x)).orderEmbOfFin hs (i+1)) = y i)
    (hw : 0 < ∑ i, y i) :
    0 < winding x ∧
    (↑(sSup (recordGaps (walkPath y))) : ℝ) / m ≤ (scaled x).val + 8*ε + 1/m ∧
    (scaled x).val ≤ (↑(sSup (recordGaps (tilted m (walkPath y)))) : ℝ) / m + 8*ε := by
  have hx : 0 < winding x := by rw [embedded_winding hs y hy]; omega
  have ho : oriented x = x := by simp [oriented,hx.not_gt]
  have hH : ∀ i : ℤ, height x (i+1) - height x i = edge x (i:Fin n) := by
    simpa only [ho] using height_step x
  refine ⟨hx,sample_scale hn (NeZero.pos m) hw (walk_period y) (clock_strict _)
    (embedded_height hH hs y hy) ?_ (fun i j _ _ => clock_bound hc hs i j)⟩
  rw [ho]
  exact (bridge_samples hH (clock_strict _) (clock_range hs)).2

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
