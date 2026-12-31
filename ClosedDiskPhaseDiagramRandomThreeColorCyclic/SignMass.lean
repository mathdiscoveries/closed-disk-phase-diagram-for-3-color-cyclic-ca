/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.RunSigns

/-! # Conditional distribution of the ordered signs at a fixed set of active sites -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n m : ℕ} [NeZero n] [NeZero m]

/-- Increments of a simple symmetric walk read from a Boolean word. -/
def increments (b : Fin m → Bool) (j : Fin m) : ℤ := if b j then 1 else -1

/-- Fix the support and read each increment at the endpoint of its step. -/
def signedPattern {S : Finset (Fin n)} (hs : S.card = m) (b : Fin m → Bool) :
    Set (Fin n → ℤ) :=
  {v | activeSites v = S ∧ ∀ i, v (S.orderEmbOfFin hs (i+1)) = increments b i}

theorem pattern_equal (p : ColorProbTriple) (hn : 3 ≤ n) {S : Finset (Fin n)}
    (hs : S.card = m) (b c : Fin m → Bool) :
    (iidColors n p).toMeasure.real {x | runCode Finset.univ x ∈ signedPattern hs b} =
    (iidColors n p).toMeasure.real {x | runCode Finset.univ x ∈ signedPattern hs c} := by
  let e := fun i => S.orderEmbOfFin hs (i+1)
  have he : Function.Injective e := fun _ _ h =>
    add_right_cancel ((S.orderEmbOfFin hs).injective h)
  let T := (Finset.univ.filter (fun i => b i ≠ c i)).image e
  rw [code_mass p hn,code_mass p hn Finset.univ,← signs_mass p T (signedPattern hs c)]
  congr 1
  ext x
  have h₁ : activeSites (fun i => if i ∈ T then -runCode ∅ x i else runCode ∅ x i) =
      activeSites (runCode ∅ x) := by
    ext i
    by_cases hi : i ∈ T <;> simp [activeSites,hi]
  simp only [Set.mem_ofPred_eq,signedPattern,h₁]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  have ht : e i ∈ T ↔ b i ≠ c i := by simp [T,he.eq_iff]
  change runCode ∅ x (e i) = _ ↔ (if e i ∈ T then -runCode ∅ x (e i)
    else runCode ∅ x (e i)) = _
  simp only [ht,increments]
  cases b i <;> cases c i <;> simp
  omega

theorem pattern_exists (x : Fin n → Fin 3) {S : Finset (Fin n)}
    (hs : S.card = m) (hx : activeSites (runCode Finset.univ x) = S) :
    ∃ b, runCode Finset.univ x ∈ signedPattern hs b := by
  let e := fun i => S.orderEmbOfFin hs (i+1)
  refine ⟨fun i => decide (runCode Finset.univ x (e i) = 1),hx,?_⟩
  intro i
  have hz : e i ∈ activeSites (runCode Finset.univ x) := hx.symm ▸ S.orderEmbOfFin_mem hs _
  simp [activeSites] at hz
  change runCode Finset.univ x (e i) = _
  rcases code_values (x := x) Finset.univ (e i) with h|h|h <;> simp_all [increments]

theorem pattern_disjoint {S : Finset (Fin n)} (hs : S.card = m) :
    Pairwise (fun b c => Disjoint {x | runCode Finset.univ x ∈ signedPattern hs b}
      {x | runCode Finset.univ x ∈ signedPattern hs c}) := by
  intro b c h
  rw [Set.disjoint_left]
  intro x hb hc
  apply h
  funext i
  have hi := (hb.2 i).symm.trans (hc.2 i)
  unfold increments at hi
  revert hi
  cases b i <;> cases c i <;> norm_num

theorem pattern_mass (p : ColorProbTriple) (hn : 3 ≤ n) {S : Finset (Fin n)}
    (hs : S.card = m) (B : Finset (Fin m → Bool)) :
    (iidColors n p).toMeasure.real (⋃ b ∈ B, {x | runCode Finset.univ x ∈ signedPattern hs b}) =
      B.card / (2:ℝ)^m *
        (iidColors n p).toMeasure.real {x | activeSites (runCode Finset.univ x) = S} := by
  let μ := (iidColors n p).toMeasure
  let E := fun b => {x | runCode Finset.univ x ∈ signedPattern hs b}
  have he (A : Finset (Fin m → Bool)) :
      μ.real (⋃ b ∈ A, E b) = (A.card:ℝ) * μ.real (E (fun _ => true)) := by
    rw [measureReal_biUnion_finset (fun _ _ _ _ h => pattern_disjoint hs h)
      (fun _ _ => (Set.toFinite _).measurableSet)]
    have ht (b) : μ.real (E b) = μ.real (E (fun _ => true)) := pattern_equal p hn hs _ _
    exact (Finset.sum_congr rfl (fun b _ => ht b)).trans (by rw [Finset.sum_const,nsmul_eq_mul])
  have hU : {x | activeSites (runCode Finset.univ x) = S} = ⋃ b ∈ Finset.univ, E b := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Finset.mem_univ,exists_const]
    exact ⟨pattern_exists x hs,fun ⟨_,h⟩ => h.1⟩
  rw [hU,he,he]
  simp
  field_simp

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
