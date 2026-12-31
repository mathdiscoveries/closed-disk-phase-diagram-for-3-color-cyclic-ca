/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Definitions

/-! # Compression of the arcs selected in the circle coverage calculation -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


variable {ι : Type} {f : ι → ℝ} {x : ℝ} {J : Finset ι}

/-- Count the reserved lengths in a subinterval by removing the rightmost start. -/
theorem pack_arcs (hf : Function.Injective f) (s : Finset ι)
    (hs : ∀ i ∈ s, ∀ j ∈ s, f i < f j → f i + x < f j)
    {a b : ℝ} (hab : a < b) (hl : ∀ i ∈ s, a ≤ f i)
    (hr : ∀ i ∈ s, f i + x < b) : a + s.card * x < b := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := Finset.exists_max_image s f h
      have hn (j) (hj : j ∈ s.erase i) : f j < f i :=
        lt_of_le_of_ne (hm j (Finset.mem_of_mem_erase hj))
          (hf.ne (Finset.ne_of_mem_erase hj))
      have he : a + (s.erase i).card * x ≤ f i := by
        by_cases ht : (s.erase i).Nonempty
        · obtain ⟨k,hk⟩ := ht
          exact (ih _ (Finset.erase_ssubset hi)
            (fun u hu v hv => hs _ (Finset.mem_of_mem_erase hu) _
              (Finset.mem_of_mem_erase hv))
            ((hl k (Finset.mem_of_mem_erase hk)).trans_lt (hn k hk))
            (fun u hu => hl _ (Finset.mem_of_mem_erase hu))
            (fun u hu => hs _ (Finset.mem_of_mem_erase hu) i hi (hn u hu))).le
        · simpa [Finset.not_nonempty_iff_eq_empty.mp ht] using hl i hi
      have hc : (s.card : ℝ) = (s.erase i).card + (1:ℝ) := by
        exact_mod_cast (Finset.card_erase_add_one hi).symm
      rw [hc]
      linarith [hr i hi]
    · simpa [Finset.not_nonempty_iff_eq_empty.mp h] using hab

/-- Number of selected starts encountered before each free coordinate, excluding the anchor. -/
def beforeCount (J : Finset ι) (f : ι → ℝ) (i : ι) : ℕ :=
  (J.filter (fun j => f j < f i)).card

/-- The anchor at zero is selected. All free coordinates lie after its reserved interval.
Each further selected start must leave room for its own interval before the next point. -/
def spacingRegion (J : Finset ι) (x : ℝ) : Set (ι → ℝ) :=
  {f | Function.Injective f ∧ (∀ i, x < f i ∧ f i < 1) ∧
    ∀ i ∈ J, f i + x < 1 ∧ ∀ j, f i < f j → f i + x < f j}

theorem before_mono {i j : ι} (hij : f i < f j) :
    beforeCount J f i ≤ beforeCount J f j := by
  apply Finset.card_le_card
  simp only [Finset.subset_iff, Finset.mem_filter]
  exact fun _ h => ⟨h.1,h.2.trans hij⟩

theorem before_strict {i j : ι} (hi : i ∈ J) (hij : f i < f j) :
    beforeCount J f i < beforeCount J f j := by
  apply Finset.card_lt_card
  constructor
  · simp only [Finset.subset_iff, Finset.mem_filter]
    exact fun _ h => ⟨h.1,h.2.trans hij⟩
  · intro h
    have h' := h (Finset.mem_filter.mpr ⟨hi,hij⟩)
    exact lt_irrefl _ (Finset.mem_filter.mp h').2

theorem close_gaps (h : f ∈ spacingRegion J x) (i : ι) :
    f i - ((beforeCount J f i:ℝ)+1)*x ∈ Set.Ioo 0 (1 - ((J.card:ℝ)+1)*x) := by
  let s := J.filter fun j => f j < f i
  have hs : s ⊆ J := Finset.filter_subset _ _
  have ha := pack_arcs h.1 s (fun u hu v _ => (h.2.2 u (hs hu)).2 v)
    (h.2.1 i).1 (fun j _ => (h.2.1 j).1.le)
    (fun j hj => (h.2.2 j (hs hj)).2 _ (Finset.mem_filter.mp hj).2)
  have hb := pack_arcs h.1 (J \ s)
    (fun u hu v _ => (h.2.2 u (Finset.mem_sdiff.mp hu).1).2 v) (h.2.1 i).2
    (fun j hj => le_of_not_gt fun hj' => (Finset.mem_sdiff.mp hj).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1,hj'⟩))
    (fun j hj => (h.2.2 j (Finset.mem_sdiff.mp hj).1).1)
  have hc : ((J \ s).card:ℝ) = J.card - (s.card:ℝ) := by
    rw [Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs)]
  rw [hc] at hb
  change f i - ((s.card:ℝ)+1)*x ∈ _
  constructor <;> linarith

theorem close_order (h : f ∈ spacingRegion J x) {i j : ι} (hij : f i < f j) :
    f i - ((beforeCount J f i:ℝ)+1)*x < f j - ((beforeCount J f j:ℝ)+1)*x := by
  let s := J.filter fun k => f k < f i
  let t := J.filter fun k => f k < f j
  have hs : s ⊆ t := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2.trans hij⟩
  have ht : t ⊆ J := Finset.filter_subset _ _
  have he := pack_arcs h.1 (t \ s)
    (fun u hu v _ => (h.2.2 u (ht (Finset.mem_sdiff.mp hu).1)).2 v) hij
    (fun k hk => le_of_not_gt fun hk' => (Finset.mem_sdiff.mp hk).2
      (Finset.mem_filter.mpr ⟨ht (Finset.mem_sdiff.mp hk).1,hk'⟩))
    (fun k hk => (h.2.2 k (ht (Finset.mem_sdiff.mp hk).1)).2 _
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2)
  rw [Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs)] at he
  change f i - ((s.card:ℝ)+1)*x < f j - ((t.card:ℝ)+1)*x
  linarith

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
