/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SpikeBound
public import Mathlib.Probability.Independence.InfinitePi

/-! # A common sequence of uniform positions for all spike counts -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

attribute [local instance] circle_prob

/-- Every interval strictly inside the chart is hit by the sampled subsequence. -/
theorem uniform_hits {I : Type} (f : ℕ → I) (hf : Function.Injective f)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : I => volume.restrict (Set.Ico (0:ℝ) 1)),
      ∃ j, x (f j) ∈ Set.Ioo a b := by
  let μ := volume.restrict (Set.Ico (0:ℝ) 1)
  have hp : 0 < μ (Set.Ioo a b) := by
    unfold μ
    rw [Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left (show Set.Ioo a b ⊆ Set.Ico (0:ℝ) 1 from
        fun _ h => ⟨ha.trans h.1.le,h.2.trans_le hb⟩),Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hlt : μ (Set.Ioo a b)ᶜ < 1 := by
    rw [prob_compl_eq_one_sub measurableSet_Ioo]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'
  rw [ae_iff]
  apply bot_unique
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) ?_
  refine Eventually.of_forall fun q => ?_
  let s := (Finset.range q).image f
  have h : s.card = q := by simp [s,Finset.card_image_of_injective _ hf]
  refine le_trans (measure_mono (t := Set.pi (s : Set I) (fun _ => (Set.Ioo a b)ᶜ)) ?_) ?_
  · intro x hx i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact fun he => hx ⟨j,he⟩
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ioo.compl),Finset.prod_const,h]

theorem uniform_dense {I : Type} (f : ℕ → I) (hf : Function.Injective f) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : I => volume.restrict (Set.Ico (0:ℝ) 1)),
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ j, x (f j) ∈ Set.Ioo a b := by
  have hd : ∀ᵐ x ∂Measure.infinitePi (fun _ : I => volume.restrict (Set.Ico (0:ℝ) 1)),
      ∀ r s : ℚ, 0 ≤ (r : ℝ) → (r : ℝ) < s → (s : ℝ) ≤ 1 →
        ∃ j, x (f j) ∈ Set.Ioo (r : ℝ) s := by
    refine ae_all_iff.mpr fun r => ae_all_iff.mpr fun s => ?_
    by_cases h : 0 ≤ (r : ℝ) ∧ (r : ℝ) < s ∧ (s : ℝ) ≤ 1
    · exact (uniform_hits f hf r s h.1 h.2.1 h.2.2).mono fun _ hx _ _ _ => hx
    exact ae_of_all _ fun _ hr hrs hs => (h ⟨hr,hrs,hs⟩).elim
  filter_upwards [hd] with x hx a b ha hab hb
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hab
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn hr'
  obtain ⟨j,u,v⟩ := hx r s (ha.trans hr.le) hs (hs'.le.trans hb)
  exact ⟨j,hr.trans u,v.trans hs'⟩

/-- Compactness turns interval hits into one prefix length for all starting positions. -/
theorem dense_prefix (y : ℕ → ℝ)
    (hd : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ j, y j ∈ Set.Ioo a b)
    {ε : ℝ} (hε : 0 < ε) (hu : ε < 1) :
    ∀ᶠ q : ℕ in atTop, ∀ u ∈ Set.Icc (0:ℝ) 1, ∃ j : Fin q,
      (if 0 < y j - u then y j - u else 1 + (y j - u)) ≤ ε := by
  let U := fun j => Set.Ioo (y j - ε) (y j) ∪ Set.Ioo (1 + y j - ε) (1 + y j)
  have hc : Set.Icc (0:ℝ) 1 ⊆ ⋃ j, U j := by
    intro u h
    rcases h.2.eq_or_lt with h'|h'
    · obtain ⟨j,hj,hj'⟩ := hd 0 ε le_rfl hε hu.le
      exact Set.mem_iUnion.mpr ⟨j,Or.inr ⟨by linarith,by linarith⟩⟩
    obtain ⟨j,hj,hj'⟩ := hd u (min 1 (u+ε)) h.1 (lt_min h' (by linarith)) (min_le_left _ _)
    exact Set.mem_iUnion.mpr ⟨j,Or.inl ⟨by linarith [(lt_min_iff.mp hj').2],hj⟩⟩
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover U
    (fun _ => isOpen_Ioo.union isOpen_Ioo) hc
  filter_upwards [eventually_gt_atTop (s.sup id)] with q hq u hu'
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hs hu')
  obtain ⟨hjs,hj⟩ := Set.mem_iUnion.mp hj
  refine ⟨⟨j,lt_of_le_of_lt (Finset.le_sup (f := id) hjs) hq⟩,?_⟩
  rcases hj with ⟨h,h'⟩|⟨h,h'⟩ <;> dsimp only <;> split <;> linarith

/-- A fixed pair of signed counts with infinitely many available spike labels. -/
abbrev Pool (m n : ℕ) := Fin m ⊕ Fin n ⊕ ℕ

/-- Read all signed positions and the first q spike positions. -/
def readMark {m n : ℕ} (q : ℕ) : Mark (m,n,q) → Pool m n :=
  Sum.map id (Sum.map id Fin.val)

theorem read_preserves (m n q : ℕ) :
    MeasurePreserving (fun x : Pool m n → ℝ => x ∘ readMark (m := m) (n := n) q)
      (Measure.infinitePi (fun _ => volume.restrict (Set.Ico (0:ℝ) 1)))
      (Measure.pi (fun _ => volume.restrict (Set.Ico (0:ℝ) 1))) := by
  have hi : Function.Injective (readMark (m := m) (n := n) q) := by
    intro i j
    rcases i with i|i|i <;> rcases j with j|j|j <;> simp [readMark,Fin.ext_iff]
  refine ⟨by unfold Function.comp; fun_prop,?_⟩
  unfold Function.comp
  rw [Measure.map_infinitePi_infinitePi_of_inj hi,Measure.infinitePi_eq_pi]

theorem read_good (m n : ℕ) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : Pool m n => volume.restrict (Set.Ico (0:ℝ) 1)),
      ∀ q, (∀ i : Mark (m,n,q), x (readMark q i) ∈ Set.Ico (0:ℝ) 1) ∧
        Function.Injective (x ∘ readMark (m := m) (n := n) q) := by
  refine ae_all_iff.mpr fun q => ?_
  let μ := fun _ : Mark (m,n,q) => volume.restrict (Set.Ico (0:ℝ) 1)
  have hx : ∀ᵐ x ∂Measure.pi μ, ∀ i, x i ∈ Set.Ico (0:ℝ) 1 :=
    ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae (μ := μ) (i := i)).eventually
      (ae_restrict_mem measurableSet_Ico)
  have hi : ∀ᵐ x ∂Measure.pi μ, ∀ i j, x i = x j → i = j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : i = j
    · exact ae_of_all _ fun _ _ => h
    filter_upwards [no_difference (m,n,q) i j h 0] with x hx he
    exact (hx (sub_eq_zero.mpr he.symm)).elim
  have hg : ∀ᵐ y ∂Measure.pi μ, (∀ i, y i ∈ Set.Ico (0:ℝ) 1) ∧ Function.Injective y := by
    filter_upwards [hx,hi] with x h h'
    exact ⟨h,fun i j => h' i j⟩
  exact (read_preserves m n q).quasiMeasurePreserving.ae hg

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
