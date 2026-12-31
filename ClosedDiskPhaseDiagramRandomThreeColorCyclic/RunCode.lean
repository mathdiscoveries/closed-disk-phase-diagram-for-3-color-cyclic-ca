/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ColorRuns

/-! # From complete runs to local signed patterns -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {n : ℕ} [NeZero n] {x : Fin n → Fin 3} {i j : Fin n} {d : ℕ}

/-- Length since the preceding zero at an endpoint, and zero off the zero set. -/
def runLength (x : Fin n → Fin 3) (i : Fin n) : ℕ :=
  if h : x i = 0 then (run_exists h).choose else 0

theorem length_run (hi : x i = 0) : runEnd x i (runLength x i) := by
  unfold runLength
  rw [dite_eq_left hi]
  exact (run_exists hi).choose_spec

theorem length_eq (h : runEnd x i d) : runLength x i = d :=
  run_unique (length_run h.1) h

theorem length_swap (i j : Fin n) (k l : ℕ) :
    runLength (runSwap x i k l) j = runLength x j := by
  by_cases hj : x j = 0
  · exact length_eq ((swap_run _ _ _).mpr (length_run hj))
  simp [runLength,hj,swap_zeros]

theorem swap_inside (h : runEnd x i d) {k l : ℕ} (hk : 0 < k) (hk' : k < d)
    (hl : 0 < l) (hl' : l < d) :
    runSwap x i k l = x ∘ Equiv.swap (i-k) (i-l) :=
  ite_eq_left ⟨d,h,hk,hk',hl,hl'⟩

/-- At sites of S read the endpoints of the nonzero string. Elsewhere
read its last two colors. Both readings vanish for strings shorter than two. -/
def runCode (S : Finset (Fin n)) (x : Fin n → Fin 3) (i : Fin n) : ℤ :=
  if 3 ≤ runLength x i then
    (x (i-1)).val - (↑(x (i-↑(if i ∈ S then runLength x i-1 else 2 : ℕ))).val : ℤ)
  else 0

theorem long_run (h : 3 ≤ runLength x i) : runEnd x i (runLength x i) := by
  by_cases hi : x i = 0
  · exact length_run hi
  simp [runLength,hi] at h

theorem code_away (S : Finset (Fin n)) (hne : i ≠ j) (k l : ℕ) :
    runCode S (runSwap x i k l) j = runCode S x j := by
  simp only [runCode,length_swap]
  split
  · rename_i h
    have ha := swap_away (long_run h) hne k l 1 (by decide) (by omega)
    rw [Nat.cast_one] at ha
    rw [ha,swap_away (long_run h) hne k l _ (by split <;> omega) (by split <;> omega)]
  rfl

theorem code_insert (hn : 3 ≤ n) {S : Finset (Fin n)} (hi : i ∉ S) :
    runCode S (runSwap x i (runLength x i-1) 2) = runCode (insert i S) x := by
  funext j
  by_cases he : i = j
  · subst j
    simp only [runCode,length_swap,hi,Finset.mem_insert_self,ite_false,ite_true]
    split
    · rename_i h
      have hd := long_run h
      have hb : runLength x i ≤ n := by
        by_contra! hh
        exact hd.2.2.2 n (NeZero.pos _) hh (by simp [hd.1])
      have hne (k : ℕ) (hk : 2 ≤ k) (hk' : k < n) : i-1 ≠ i-(k:Fin n) := by
        intro heq
        have he' := congrArg Fin.val (sub_right_inj.mp heq)
        rw [Fin.val_one',Fin.val_natCast,Nat.mod_eq_of_lt hk',
          Nat.mod_eq_of_lt (by omega)] at he'
        omega
      rw [swap_inside hd (by omega) (by omega) (by omega) (by omega),
        Function.comp_apply,Function.comp_apply,Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (hne _ (by omega) (by omega)) (hne _ (by omega) (by omega))]
    rfl
  rw [code_away S he]
  simp [runCode,Ne.symm he]

theorem length_mass (p : ColorProbTriple) (i : Fin n) (A : Set (Fin n → Fin 3)) :
    (iidColors n p).toMeasure.real {x | runSwap x i (runLength x i-1) 2 ∈ A} =
      (iidColors n p).toMeasure.real A := by
  let μ := (iidColors n p).toMeasure
  let F := fun x => runSwap x i (runLength x i-1) 2
  have hf : Function.Involutive F := by
    intro x
    simp only [F,length_swap]
    exact swap_twice i _ _ x
  have he : μ.map F = μ := by
    apply Measure.ext_of_singleton
    intro x
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
    have hs : F ⁻¹' {x} = {F x} := by ext y; exact hf.eq_iff
    rw [hs]
    unfold F runSwap
    split
    · change Measure.pi _ _ = Measure.pi _ _
      rw [Measure.pi_singleton,Measure.pi_singleton]
      apply Equiv.prod_comp (Equiv.swap (i-↑(runLength x i-1)) (i-↑(2:ℕ)))
        (fun j => (PMF.ofFintype (fun a => ENNReal.ofReal (p.val a)) (color_sum p)).toMeasure {x j})
    rfl
  have hm := congrArg (fun ν : Measure (Fin n → Fin 3) => ν A) he
  rw [Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet] at hm
  exact congrArg ENNReal.toReal hm

theorem code_mass (p : ColorProbTriple) (hn : 3 ≤ n) (S : Finset (Fin n))
    (A : Set (Fin n → ℤ)) :
    (iidColors n p).toMeasure.real {x | runCode S x ∈ A} =
      (iidColors n p).toMeasure.real {x | runCode ∅ x ∈ A} := by
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert i S hi ih =>
    rw [← ih,← length_mass p i {x | runCode S x ∈ A}]
    simp only [Set.mem_ofPred_eq,code_insert hn hi]

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
