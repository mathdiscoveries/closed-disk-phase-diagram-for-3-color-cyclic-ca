/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Sprinkling
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Mixture

/-! # The large-spike limit conditional on the two signed counts -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

attribute [local instance] circle_prob

variable {m n : ℕ}

theorem signed_read (x : Pool m n → ℝ) (q : ℕ) :
    (x ∘ readMark q) ∘ signedIn (m := m) (n := n) q = x ∘ readMark 0 := by
  funext i
  rcases i with i|i|i
  · rfl
  · rfl
  exact Fin.elim0 i

/-- Reversing the coordinate for negative total sign allows the same
compactness argument on both orientations. -/
theorem dense_stops (x : Pool m n → ℝ)
    (hx : ∀ q, ∀ i : Mark (m,n,q), x (readMark q i) ∈ Set.Ico (0:ℝ) 1)
    (hd : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ j, x (.inr (.inr j)) ∈ Set.Ioo a b)
    {ε : ℝ} (hε : 0 < ε) (hu : ε < 1) :
    ∀ᶠ q : ℕ in atTop, ∀ i : Mark (m,n,q), ∃ j, sign (m,n,q) j = 0 ∧
      arc (m,n,q) (x ∘ readMark q) i j ≤ ε := by
  let y := fun j => x (.inr (.inr j))
  have hr : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ j, 1 - y j ∈ Set.Ioo a b := by
    intro a b ha hab hb
    obtain ⟨j,hj,hj'⟩ := hd (1-b) (1-a) (by linarith) (by linarith) (by linarith)
    refine ⟨j,?_,?_⟩ <;> unfold y <;> linarith
  filter_upwards [dense_prefix y hd hε hu, dense_prefix (fun j => 1-y j) hr hε hu]
    with q hp hm i
  have hh := hx q i
  by_cases he : m < n
  · obtain ⟨j,hj⟩ := hm (1 - x (readMark q i))
      ⟨sub_nonneg.mpr hh.2.le,sub_le_self _ hh.1⟩
    rw [sub_sub_sub_cancel_left] at hj
    refine ⟨.inr (.inr j),by simp [sign],?_⟩
    simp only [arc,he,ite_true]
    exact hj
  obtain ⟨j,hj⟩ := hp (x (readMark q i)) ⟨hh.1,hh.2.le⟩
  refine ⟨.inr (.inr j),by simp [sign],?_⟩
  simp only [arc,he,ite_false]
  exact hj

theorem spike_path_limit (m n : ℕ) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : Pool m n => volume.restrict (Set.Ico (0:ℝ) 1)),
      Tendsto (fun q => stepSpikeMax (m,n,q) (x ∘ readMark q)) atTop
        (𝓝 (stepSpikeMax (m,n,0) (x ∘ readMark 0))) := by
  let f := fun j : ℕ => (Sum.inr (Sum.inr j) : Pool m n)
  have hf : Function.Injective f := by intro i j; simp [f]
  filter_upwards [read_good m n,uniform_dense f hf] with x hx hd
  let y := fun q => x ∘ readMark (m := m) (n := n) q
  have hy (q) : ∀ i, y q i ∈ Set.Ico (0:ℝ) 1 := (hx q).1
  have he (q) : y q ∘ signedIn q = y 0 := signed_read x q
  let t := stepSpikeMax (m,n,0) (y 0)
  have ht : t.val < 1 := spike_free_short _ rfl _ (hy 0) (hx 0).2
  have small {b : ℝ} (hb : 0 < b) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < b :=
    (gt_mem_nhds hb : Set.Iio b ∈ 𝓝 (0:ℝ)) |> fun h => mem_nhdsWithin_of_mem_nhds h
  have pos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  have hsep : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j, ε ≤ arc (m,n,0) (y 0) i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact (small (arc_bounds (hy 0) i j).1).mono fun _ h => h.le
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨ε,h,hε,hu,hδ'⟩ := (hsep.and (pos.and
    ((small (show (0:ℝ) < 1 by norm_num)).and
      (small (show (0:ℝ) < δ/3 by positivity))))).exists
  change 0 < ε at hε
  filter_upwards [dense_stops x (fun q => (hx q).1) hd hε hu] with q hq
  have hl := signed_lower (hy q)
  rw [he q] at hl
  have hu' : (stepSpikeMax (m,n,q) (y q)).val ≤ t.val + 2*ε := by
    refine spike_upper (hy q) (hx q).2 hε t.property.1 ?_ ?_ hq
    · apply (signed_stops (hy q) t.property.1 ht).mp
      rw [he q]
    intro i j hi hj
    obtain ⟨i,rfl⟩ := signed_range i hi
    obtain ⟨j,rfl⟩ := signed_range j hj
    change ε ≤ arc (m,n,0) (y q ∘ signedIn q) i j
    rw [he q]
    exact h i j
  change dist (stepSpikeMax (m,n,q) (y q)).val t.val < δ
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

theorem spike_open_limit (m n : ℕ) {S : Set TimePoint} (hS : IsOpen S) :
    (conditionalLaw (m,n,0)).toMeasure S ≤
    liminf (fun q => (conditionalLaw (m,n,q)).toMeasure S) atTop := by
  let μ := Measure.infinitePi (fun _ : Pool m n => volume.restrict (Set.Ico (0:ℝ) 1))
  let F := fun q (x : Pool m n → ℝ) => stepSpikeMax (m,n,q) (x ∘ readMark q)
  have hm (q) : Measurable (F q) :=
    (stepSpikeMax_measurable _).comp (read_preserves m n q).measurable
  let g := fun q => (F q ⁻¹' S).indicator (fun _ => (1:ℝ≥0∞))
  have hg (q) : Measurable (g q) :=
    measurable_const.indicator (hS.measurableSet.preimage (hm q))
  have he (q) : (conditionalLaw (m,n,q)).toMeasure S = ∫⁻ x, g q x ∂μ := by
    unfold g
    rw [lintegral_indicator (hS.measurableSet.preimage (hm q))]
    simp only [setLIntegral_const,one_mul]
    change (Measure.pi _).map (stepSpikeMax (m,n,q)) S = _
    rw [Measure.map_apply (stepSpikeMax_measurable _) hS.measurableSet,
      ← (read_preserves m n q).measure_preimage
        (hS.measurableSet.preimage (stepSpikeMax_measurable _)).nullMeasurableSet]
    rfl
  simp only [he]
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le hg)
  filter_upwards [spike_path_limit m n] with x hx
  by_cases h : F 0 x ∈ S
  · have ht : ∀ᶠ q in atTop, F q x ∈ S := hx.eventually (hS.mem_nhds h)
    have ha : ∀ᶠ q in atTop, g 0 x ≤ g q x := by
      filter_upwards [ht] with q hq
      simp [g,h,hq]
    exact le_liminf_of_le (h := ha)
  simp [g,h]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
