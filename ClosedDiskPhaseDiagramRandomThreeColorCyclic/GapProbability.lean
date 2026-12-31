/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.RotateUniform
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Gaps

/-! # Joint probabilities for selected long gaps -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

local notation "U" => (volume.restrict (Set.Ico (0:ℝ) 1))

theorem uniform_locations (ι : Type) [Fintype ι] :
    ∀ᵐ f ∂Measure.pi (fun _ : ι => U), (∀ i, f i ∈ Set.Ico (0:ℝ) 1) ∧ Function.Injective f := by
  have he : Measure.pi (fun _ : ι => U) =
      volume.restrict (Set.univ.pi fun _ : ι => Set.Ico (0:ℝ) 1) :=
    (Measure.restrict_pi_pi (fun _ : ι => volume) _).symm
  rw [he]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico),
    ae_restrict_of_ae volume_injective] with f hf hi
  exact ⟨fun i => hf i trivial,hi⟩

theorem gap_probability (n : ℕ) (A : Finset (Mark (0,0,n))) {x : ℝ}
    (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    Measure.pi (fun _ : Mark (0,0,n) => U) {f | ∀ i ∈ A, ∀ j, x < arc (0,0,n) f i j} =
    ENNReal.ofReal (1 - A.card * x) ^ (n-1) := by
  have := circle_prob
  by_cases hn : A.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨p,hp⟩ := hn
  let ι := Mark (0,0,n)
  let J := Finset.univ.filter (fun i : {i : ι // i ≠ p} => i.val ∈ A)
  have hm := spacing_measurable J hx.1.le
  have hcard : Fintype.card {i : ι // i ≠ p} = n - 1 := by
    have ht := remaining_starts Finset.univ p (Finset.mem_univ _)
    simp [ι, Mark] at ht ⊢
  have hj : (J.card : ℝ) + 1 = A.card := by exact_mod_cast remaining_starts A p hp
  trans Measure.pi (fun _ : {i : ι // i ≠ p} => U) (spacingRegion J x)
  · refine (measure_congr ?_).trans (uniform_pivot p _ hm)
    filter_upwards [uniform_locations ι] with f hf
    exact propext (pivot_gaps A p hp hf.1 hf.2 hx.2)
  have hs : spacingRegion J x ⊆ Set.univ.pi (fun _ => Set.Ico (0:ℝ) 1) :=
    fun _ hf i _ => ⟨hx.1.le.trans (hf.2.1 i).1.le, (hf.2.1 i).2⟩
  rw [← Measure.restrict_pi_pi (fun _ => volume) (fun _ => Set.Ico (0:ℝ) 1),
    Measure.restrict_apply hm, Set.inter_eq_self_of_subset_left hs,
    ← volume_pi, spacing_volume J hx.1.le,hcard,hj]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
