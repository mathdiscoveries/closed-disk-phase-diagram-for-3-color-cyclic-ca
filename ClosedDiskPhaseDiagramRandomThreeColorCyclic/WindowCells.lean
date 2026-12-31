/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.MarkCompare
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Windows
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.FineGrid
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.PaintLimit

/-! # Open events under discretization of finitely many marked locations -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


open Fin.CommRing
variable {k : Counts}
theorem windows_separate {n : ℕ} [NeZero n] (hn : 3 ≤ n) {u : Mark k → Fin n}
    (hu : Function.Injective u) {g : Mark k → ℝ} (hc : ∀ i, g i ∈ cell (u i))
    (hs : ∀ i j, 3/(n:ℝ) < arc k g i j) :
    Function.Injective (Function.uncurry (window ∘ u)) := by
  have hf (i j) : 2 < forwardSteps (reading k u i) (reading k u j) := by
    have h := (abs_le.mp (mark_arc hu hc i j)).1
    have hp : 0 < (n:ℝ) := by positivity
    have h' := (div_lt_iff₀ hp).mp (hs i j)
    field_simp at h
    exact_mod_cast (show (2:ℝ) < forwardSteps (reading k u i) (reading k u j) by linarith)
  have h (i j) : 2 < forwardSteps (u i) (u j) := by
    by_cases h : k.1 < k.2.1
    · simpa [reading,h,forward_neg] using hf j i
    simpa [reading,h] using hf i j
  have h₁ (i j) : u i + 1 ≠ u j := by
    intro he
    have := h i j
    rw [forward_unique _ _ 1 (by decide) (by omega) (by simpa using he)] at this
    omega
  have h₂ (i j) : u i + 1 + 1 ≠ u j := by
    intro he
    have := h i j
    rw [forward_unique _ _ 2 (by decide) (by omega)
      (by rw [show (2:ℕ) = 1+1 from rfl,Nat.cast_add,Nat.cast_one,← add_assoc,he])] at this
    omega
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  change window (u i) a = window (u j) b at he
  by_cases hij : i = j
  · subst j
    exact Prod.ext rfl (window_inj hn _ he)
  have hne := hu.ne hij
  exfalso
  fin_cases a <;> fin_cases b <;> simp [window] at he
  · exact hne he
  · exact h₁ j i (eq_sub_iff_add_eq.mp he.symm)
  · exact h₂ j i (eq_sub_iff_add_eq.mp he.symm)
  · exact h₁ i j (eq_sub_iff_add_eq.mp he)
  · exact hne he
  · exact h₁ j i he.symm
  · exact h₂ i j (eq_sub_iff_add_eq.mp he)
  · exact h₁ i j he
  exact hne he

theorem mark_open_limit {f : ℕ → ℕ} [∀ i, NeZero (f i)] (hf : Tendsto f atTop atTop)
    {L : ℕ → ℕ} (hl : ∀ᶠ i in atTop, 0 < L i ∧ 2*L i ≤ f i)
    (hm : Tendsto (fun i => (L i:ℝ)/f i) atTop (𝓝 0))
    {S : Set TimePoint} (hS : IsOpen S)
    (T : (i : ℕ) → Finset (Mark k → Fin (f i)))
    (hT : ∀ i (u : Mark k → Fin (f i)), Function.Injective (Function.uncurry (window ∘ u)) →
      (∀ x : Fin (f i) → Fin 3, (∀ j, marked x j ↔ ∃ l, u l = j) →
        (∀ l, jump x (u l) = label k l) → x ∈ scaled ⁻¹' S ∪ gridMiss (L i)) → u ∈ T i) :
    (conditionalLaw k).toMeasure S ≤
      liminf (fun i => (Measure.pi fun _ : Mark k => volume.restrict (Set.Ico (0:ℝ) 1))
        (⋃ u ∈ T i, Set.univ.pi fun l => cell (u l))) atTop := by
  let μ := Measure.pi fun _ : Mark k => volume.restrict (Set.Ico (0:ℝ) 1)
  let E := fun i => ⋃ u ∈ T i, Set.univ.pi fun l => cell (u l)
  have hE (i) : MeasurableSet (E i) :=
    MeasurableSet.biUnion (T i).countable_toSet (fun u _ =>
      MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  let G := fun i => (E i).indicator (fun _ => (1:ℝ≥0∞))
  have hG (i) : Measurable (G i) := measurable_const.indicator (hE i)
  have he (i) : μ (E i) = ∫⁻ x, G i x ∂μ := by
    simp only [G,lintegral_indicator (hE i),setLIntegral_const,one_mul]
  change (μ.map (stepSpikeMax k)) S ≤ liminf (fun i => μ (E i)) atTop
  simp only [he]
  rw [Measure.map_apply (stepSpikeMax_measurable _) hS.measurableSet,
    ← lintegral_indicator_one (hS.measurableSet.preimage (stepSpikeMax_measurable _))]
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le hG)
  filter_upwards [uniform_locations (Mark k)] with g hg
  by_cases h : stepSpikeMax k g ∈ S
  swap
  · simp [h]
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hS _ h
  have ht (a b : ℝ) : Tendsto (fun i => (a*(L i:ℝ)+b)/f i) atTop (𝓝 0) := by
    simpa only [add_div,mul_div_assoc,mul_zero,add_zero,Function.comp_def] using
      (hm.const_mul a).add ((tendsto_const_div_atTop_nhds_zero_nat b).comp hf)
  have hs : ∀ᶠ i in atTop, ∀ a b, (2*(L i:ℝ)+3)/f i < arc k g a b :=
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      (ht 2 3).eventually (gt_mem_nhds (arc_bounds hg.1 a b).1)
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hf.eventually (separated_cells g hg.2),hf.eventually (eventually_ge_atTop 3),
    (ht 4 2).eventually (gt_mem_nhds hε),hs,hl] with i hd hn herr hs' hl'
  choose u hu using fun a => cells_cover (f i) (hg.1 a)
  have hi : Function.Injective u := by
    intro a b hab
    by_contra he'
    have := hd u hu a b he'
    rw [hab] at this
    omega
  have hw := windows_separate hn hi hu (fun a b => lt_of_le_of_lt
    (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) (hs' a b))
  have hu' : u ∈ T i := by
    apply hT i u hw
    intro x he hj
    by_cases hgrid : x ∈ gridMiss (L i)
    · exact Or.inr hgrid
    left
    apply hb
    change dist (scaled x).val (stepSpikeMax k g).val < ε
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (mark_compare hn hl'.1 hl'.2 (not_not.mp hgrid) hi he hj hg.1 hu hs') herr
  have hmem : g ∈ E i := Set.mem_iUnion₂.mpr ⟨u,hu',fun a _ => hu a⟩
  simp [h,G,hmem]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
