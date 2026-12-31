/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Amplify
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.FiniteCriteria

/-! # Convergence criterion for every finite step-and-spike law -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


/-- The trial estimate survives weak limits on an open neighborhood of zero. -/
theorem high_no_atom {f : ℕ → ℕ} {p : ℕ → ColorProbTriple} {ν : Law}
    (hf : Tendsto f atTop atTop)
    (hi : Tendsto (fun i => intensity (f i) (p i)) atTop atTop)
    (hl : Tendsto (fun i => lawScaledTransient (f i) (p i)) atTop (𝓝 ν)) :
    ν.toMeasure.real {0} = 0 := by
  let c : ℝ := 1 - ((1/3)^8 * (1 - Real.exp (-1)) / 8)^5
  have he := Real.exp_pos (-1)
  have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hc : c < 1 := sub_lt_self _ (by have := sub_pos.mpr h1; positivity)
  have hp : 0 ≤ c := sub_nonneg.mpr (pow_le_one₀ (by have := sub_pos.mpr h1; positivity)
    (by linarith))
  apply le_antisymm _ measureReal_nonneg
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_pow_atTop_nhds_zero_of_lt_one hp hc)
  filter_upwards [eventually_gt_atTop 0] with r hr
  let U := {t : TimePoint | t.val < 1/(20*r)}
  have hu : IsOpen U := isOpen_lt continuous_subtype_val continuous_const
  have hs : ({0} : Set TimePoint) ⊆ U := Set.singleton_subset_iff.mpr
    (show (0:ℝ) < 1/(20*r) by positivity)
  have hle : ν.toMeasure {0} ≤ ENNReal.ofReal (c^r) := by
    refine (measure_mono hs).trans ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl hu).trans ?_)
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [hf.eventually (eventually_ge_atTop (120*r)),
      hi.eventually (eventually_ge_atTop (240*(r:ℝ)))] with i hn h
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (pow_nonneg hp _)).mpr
      (trial_bound hr hn (p i) h)
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (pow_nonneg hp _)).mp hle

theorem nonzero_of_atom {f : ℕ → ℕ} {p : ℕ → ColorProbTriple} {ν : Law}
    (hf : Tendsto f atTop atTop)
    (hl : Tendsto (fun i => lawScaledTransient (f i) (p i)) atTop (𝓝 ν))
    (ha : 0 < ν.toMeasure.real {0}) {z : Disk}
    (hz : Tendsto (fun i => diskInvariant (f i) (p i)) atTop (𝓝 z)) :
    z ≠ 0 ∧ ν = diskLaw z := by
  have h : z ≠ 0 := by
    rintro rfl
    rw [tendsto_subtype_rng] at hz
    change Tendsto _ _ (𝓝 (0:ℂ)) at hz
    rw [tendsto_zero_iff_norm_tendsto_zero] at hz
    simp only [disk_radius] at hz
    have ht : Tendsto (fun i => (1 + intensity (f i) (p i))⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hz, Eventually.of_forall fun i => inv_pos.mpr
        (add_pos_of_pos_of_nonneg zero_lt_one (intensity_nonnegative _ _))⟩
    have hh := tendsto_inv_nhdsGT_zero.comp ht
    simp only [Function.comp_def, inv_inv] at hh
    apply ha.ne' (high_no_atom hf _ hl)
    apply tendsto_atTop.2
    intro b
    filter_upwards [hh.eventually (eventually_ge_atTop (1+b))] with i hi
    exact le_of_add_le_add_left hi
  exact ⟨h,tendsto_nhds_unique hl (nonzero_forward h hf hz)⟩

theorem finite_iff (p : ℕ → ColorProbTriple) (a b : ℝ≥0) :
    Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 (lawStepSpike a b)) ↔
      Tendsto (fun n => intensity n (p n)) atTop (𝓝 (a:ℝ)) ∧
      Tendsto (fun n => phase n (p n)) atTop (𝓝 (turn b)) := by
  constructor
  · intro h
    obtain ⟨z,hz,hl,ht,_⟩ := disk_point a b
    rw [← hl,← ht,← polar_iff z hz]
    apply tendsto_of_subseq_tendsto
    intro g hg
    obtain ⟨w,k,hk,hw⟩ := CompactSpace.tendsto_subseq (fun i => diskInvariant (g i) (p (g i)))
    have hf := hg.comp hk.tendsto_atTop
    have he := (nonzero_of_atom (p := p ∘ g ∘ k) hf (h.comp hf) (zero_atom_pos a b) hw).2
    have hwz : w = z := disk_injective (he.symm.trans (by rw [diskLaw,ite_eq_right hz,hl,ht]))
    exact ⟨k,hwz ▸ hw⟩
  exact fun h => finite_forward a b (f := id) tendsto_id h.1 h.2

/-- The paper's corollary "Positive spike-free dichotomy".
Exact minimum-count condition for positive finite spike-free limits. -/
theorem spike_free_iff (p : ℕ → ColorProbTriple) (a : ℝ≥0) (ha : 0 < a) :
    Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 (lawStepSpike a 0)) ↔
      Tendsto (fun n => intensity n (p n)) atTop (𝓝 (a : ℝ)) ∧
      Tendsto (fun n => minCount n (p n)) atTop atTop := by
  rw [finite_iff,NNReal.coe_zero,turn_zero]
  exact ⟨fun h => ⟨h.1,phase_minimum ha h.1 h.2⟩,fun h => ⟨h.1,minimum_phase h.1 h.2⟩⟩

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
