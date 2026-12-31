/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.SignMass
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Embedded
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.LoopWalk
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Recode

/-! # Transfer of lower probability bounds from sign words to the ring -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n m : ℕ} [NeZero n] [NeZero m]

/-- Words with positive winding for which the two record statistics force
membership in U with the indicated margin for clock error. -/
def forcingWords (m : ℕ) [NeZero m] (ε : ℝ) (U : Set TimePoint) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun b =>
    0 < ∑ i, increments b i ∧
    ∀ t : TimePoint,
      (↑(sSup (recordGaps (walkPath (increments b)))) : ℝ)/m ≤ t.val + 8*ε + 1/m →
      t.val ≤ (↑(sSup (recordGaps (tilted m (walkPath (increments b))))) : ℝ)/m + 8*ε →
      t ∈ U

theorem positive_slice (p : ColorProbTriple) (hn : 3 ≤ n) (ε : ℝ) (U : Set TimePoint)
    {S : Finset (Fin n)} (hs : S.card = m)
    (hc : ∀ x : Fin n → Fin 3, activeSites (runCode Finset.univ x) = S → ∀ j ≤ n,
      |sampleCount p (prefixSites n j) (runCode Finset.univ x) - (j:ℝ)/n| < 2*ε) :
    (forcingWords m ε U).card / (2:ℝ)^m *
      (iidColors n p).toMeasure.real {x | activeSites (runCode Finset.univ x) = S} ≤
    (iidColors n p).toMeasure.real {x | activeSites (runCode Finset.univ x) = S ∧
        0 < winding x ∧ scaled x ∈ U} := by
  rw [← pattern_mass p hn hs]
  refine measureReal_mono ?_
  intro x hx
  obtain ⟨b,hb,hx'⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨hw,hu⟩ := (Finset.mem_filter.mp hb).2
  obtain ⟨he,hy⟩ := hx'
  subst S
  obtain ⟨hw',ha,hb'⟩ := embedded_bounds hn (hc x rfl) hs (increments b) hy hw
  exact ⟨rfl,hw',hu _ ha hb'⟩

theorem reflected_mass (p : ColorProbTriple) (U : Set TimePoint) :
    2 * (iidColors n p).toMeasure.real {x | 0 < winding x ∧ scaled x ∈ U} ≤
      (iidColors n p).toMeasure.real {x | scaled x ∈ U} := by
  let μ := (iidColors n p).toMeasure
  let A := {x : Fin n → Fin 3 | 0 < winding x ∧ scaled x ∈ U}
  let R := Equiv.neg (Fin n)
  let B := {x : Fin n → Fin 3 | x ∘ R ∈ A}
  have hr (x : Fin n → Fin 3) : winding (x ∘ R) = -winding x := reverse_sum x
  have hd : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hx hy
    have h := hy.1
    rw [hr] at h
    exact (not_lt_of_ge (neg_nonpos.mpr hx.1.le)) h
  change 2 * μ.real A ≤ μ.real _
  rw [two_mul]
  have he : μ.real (A ∪ B) = μ.real A + μ.real A := by
    rw [measureReal_union hd (Set.toFinite _).measurableSet,show μ.real B = μ.real A from iid_perm p R A]
  rw [← he]
  refine measureReal_mono ?_
  intro x hx
  rcases hx with hx|hx
  · exact hx.2
  have hw := hx.1
  rw [hr] at hw
  have ht : tau (x ∘ R) = tau x := by
    have heq : x ∘ R = oriented x := by rw [oriented,ite_eq_left (by omega : winding x < 0)]; rfl
    rw [heq]
    unfold tau
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq,oriented_repeat]
  change scaled x ∈ U
  have hs : scaled (x ∘ R) = scaled x := by simp only [scaled,ht]
  exact hs ▸ hx.2

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
