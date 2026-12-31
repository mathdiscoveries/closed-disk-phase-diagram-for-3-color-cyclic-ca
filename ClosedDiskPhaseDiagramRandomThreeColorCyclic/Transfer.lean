/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Realize
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.LeftDensity
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Compactness and diagonal transfer for laws indexed by the disk -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

variable {F : ℕ → ColorProbTriple → Law}
  (forward : ∀ (f : ℕ → ℕ) (p : ℕ → ColorProbTriple) (z : Disk), Tendsto f atTop atTop →
    Tendsto (fun i => diskInvariant (f i) (p i)) atTop (𝓝 z) →
    Tendsto (fun i => F (f i) (p i)) atTop (𝓝 (diskLaw z)))
include forward

/-- Section 7.3 of the earlier written proof (sources/proof.md)
uses compactness twice, first to identify a candidate and
then to rule out every other cluster point. -/
theorem transfer_iff (f : ℕ → ℕ) (p : ℕ → ColorProbTriple) (ν : Law) (hf : Tendsto f atTop atTop) :
    Tendsto (fun i => F (f i) (p i)) atTop (𝓝 ν) ↔
      ∃ z : Disk, Tendsto (fun i => diskInvariant (f i) (p i)) atTop (𝓝 z) ∧ ν = diskLaw z := by
  let u := fun i => diskInvariant (f i) (p i)
  have unique (h : Tendsto (fun i => F (f i) (p i)) atTop (𝓝 ν))
      (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) (z : Disk) (hz : Tendsto (u ∘ g) atTop (𝓝 z)) :
      ν = diskLaw z :=
    tendsto_nhds_unique (h.comp hg) (forward (f ∘ g) (p ∘ g) z (hf.comp hg) hz)
  constructor
  · intro h
    obtain ⟨z,g,hg,hz⟩ := CompactSpace.tendsto_subseq u
    have he := unique h g hg.tendsto_atTop z hz
    refine ⟨z,?_,he⟩
    apply tendsto_of_subseq_tendsto
    intro s hs
    obtain ⟨w,k,hk,hw⟩ := CompactSpace.tendsto_subseq (u ∘ s)
    have hwz := disk_injective ((unique h (s ∘ k) (hs.comp hk.tendsto_atTop) w hw).symm.trans he)
    exact ⟨k,hwz ▸ hw⟩
  rintro ⟨z,hz,rfl⟩
  exact forward f p z hf hz

theorem transfer_at (p : ℕ → ColorProbTriple) (z : Disk) :
    Tendsto (fun i => F i (p i)) atTop (𝓝 (diskLaw z)) ↔
      Tendsto (fun i => diskInvariant i (p i)) atTop (𝓝 z) := by
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := (transfer_iff forward id p (diskLaw z) tendsto_id).mp h
    rw [disk_injective he]
    exact hw
  exact forward id p z tendsto_id

/-- Diagonal use of the realizing triples avoids choosing a uniform
rate of approximation in the disk parameter. -/
theorem transfer_continuous : Continuous diskLaw := by
  let : MetricSpace Law := TopologicalSpace.metrizableSpaceMetric Law
  apply continuous_iff_continuousAt.mpr
  intro z
  unfold ContinuousAt
  apply tendsto_of_subseq_tendsto
  intro w hw
  choose p _ hp using fun i => realize_coordinate (w i)
  have hl (i) := forward id (p i) (w i) tendsto_id (hp i)
  let ε (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have choose_n (i : ℕ) : ∃ n : ℕ, i ≤ n ∧
      dist (w i) (diskInvariant n (p i n)) < ε i ∧
      dist (F n (p i n)) (diskLaw (w i)) < ε i := by
    have hpos : 0 < ε i := by unfold ε; positivity
    apply Eventually.exists (f := atTop)
    filter_upwards [eventually_ge_atTop i, Metric.tendsto_nhds.mp (hp i) _ hpos,
      Metric.tendsto_nhds.mp (hl i) _ hpos] with n hn h₁ h₂
    exact ⟨hn, (dist_comm _ _).trans_lt h₁, h₂⟩
  choose f hf using choose_n
  have htop : Tendsto f atTop atTop := tendsto_atTop_mono (fun i => (hf i).1) tendsto_id
  have hu : Tendsto (fun i => diskInvariant (f i) (p i (f i))) atTop (𝓝 z) :=
    hw.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => (hf i).2.1.le) hε)
  refine ⟨id,?_⟩
  exact (forward f (fun i => p i (f i)) z htop hu).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (hf i).2.2.le) hε)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
