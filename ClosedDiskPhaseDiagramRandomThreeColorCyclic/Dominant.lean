/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.QuietLimit
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Weights
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Moments

/-! # Single dominant color with vanishing expected 12 pairs -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing

variable {f : ℕ → ℕ} {p : ℕ → ColorProbTriple} (hf : Tendsto f atTop atTop)
  (hp : Tendsto (fun i => (f i:ℝ)*(p i).val 1*(p i).val 2) atTop (𝓝 0))
include hf hp

theorem quiet_transfer (a : Fin 3) (hcount : Tendsto (fun i => (f i:ℝ)*(p i).val a) atTop atTop)
    (R : ∀ n : ℕ, [NeZero n] → (Fin n → Fin 3) → TimePoint) (V : ℕ → Law) {ν : Law}
    (hv : Tendsto V atTop (𝓝 ν))
    (hV : ∀ i, [NeZero (f i)] → ∀ S : Set TimePoint, MeasurableSet S →
      (V i).toMeasure S = (iidColors (f i) (p i)).toMeasure {x | R (f i) x ∈ S})
    (hr : ∀ n : ℕ, [NeZero n] → 3 ≤ n → ∀ x : Fin n → Fin 3,
      (∀ i, ¬ (x i = 1 ∧ x (i+1) = 2) ∧ ¬ (x i = 2 ∧ x (i+1) = 1)) →
      R n x = scaled x ∨ (R n x = 0 ∧ ((∃ i, x i=a) →
        ∀ i : ℤ, i ∈ records (height x) ↔ x i = a))) :
    Tendsto (fun i => lawScaledTransient (f i) (p i)) atTop (𝓝 ν) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro S hS
  obtain ⟨ε,hε,hsmall⟩ := near_zero_open hS
  have h1 : Tendsto (fun i => ENNReal.ofReal (2*(f i:ℝ)*(p i).val 1*(p i).val 2))
      atTop (𝓝 0) := by
    simpa only [mul_assoc,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hp.const_mul 2)
  have ht := h1.add (empty_vanish hε.1 hcount)
  rw [zero_add] at ht
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hv hS).trans ?_
  rw [← ENNReal.liminf_add_of_right_tendsto_zero ht
    (fun i => (lawScaledTransient (f i) (p i)).toMeasure S)]
  refine liminf_le_liminf ?_
  filter_upwards [hf.eventually (eventually_ge_atTop 3),
    ((tendsto_natCast_atTop_atTop.comp hf).const_mul_atTop hε.1).eventually
      (eventually_ge_atTop 4)] with i hn hlarge
  change 4 ≤ ε*(f i:ℝ) at hlarge
  let : NeZero (f i) := ⟨by omega⟩
  rw [hV _ _ hS.measurableSet]
  refine quiet_comparison hn (p i) a (R (f i)) hS hε hlarge ?_
  intro x he hb hx
  rcases hr _ hn x he with h | ⟨hz,hrec⟩
  · rwa [h] at hx
  rw [hz] at hx
  exact hsmall hx _ (covered_bound hn hε (Nat.le_floor (by norm_num; linarith)) a hrec hb)

theorem quiet_dense (hc : Tendsto (fun i => (f i:ℝ)*(p i).val 1) atTop atTop) :
    Tendsto (fun i => lawScaledTransient (f i) (p i)) atTop (𝓝 (lawStepSpike 0 0)) := by
  rw [law_origin]
  refine quiet_transfer hf hp 1 hc (fun _ _ _ => 0) _ tendsto_const_nhds ?_ ?_
  · intro i _ S hs
    change Measure.dirac (0 : TimePoint) S = _
    rw [Measure.dirac_apply' _ hs]
    by_cases h : (0 : TimePoint) ∈ S <;> simp [h]
  · intro n _ hn x he
    exact Or.inr ⟨rfl,quiet_records he⟩

theorem quiet_rare (hc : Tendsto (fun i => (f i:ℝ)*(p i).val 0) atTop atTop)
    (c : ℝ≥0) (h1 : Tendsto (fun i => (f i:ℝ)*(p i).val 1) atTop (𝓝 (c:ℝ))) :
    Tendsto (fun i => lawScaledTransient (f i) (p i)) atTop (𝓝 (lawStepSpike 0 c)) := by
  let q : ℕ → ColorProbTriple := fun i => ⟨![1-(p i).val 1,(p i).val 1,0],
    prob_vec (sub_nonneg.mpr (color_le (p i) 1)) ((p i).property.1 1) le_rfl (by ring)⟩
  have hv : Tendsto (fun i => lawScaledTransient (f i) (q i)) atTop (𝓝 (lawStepSpike 0 c)) := by
    have he : ∀ᶠ i in atTop, f i - 1 + 1 = f i :=
      (hf.eventually (eventually_ge_atTop 1)).mono fun _ h => Nat.sub_add_cancel h
    have ht := varying_rare_limit c 1 one_ne_zero q (fun i => f i - 1)
      ((tendsto_sub_atTop_nat 1).comp hf) (fun _ => rfl) (h1.congr' (by
        filter_upwards [he] with i hi
        rw [hi]; rfl))
    simp only [↓reduceIte] at ht
    exact ht.congr' (he.mono fun i hi => by rw [hi])
  refine quiet_transfer hf hp 0 hc
    (fun _ _ x => scaled (fun j => if x j = 1 then 1 else 0)) _ hv ?_ ?_
  · intro i _ S hs
    rw [scaled_apply _ _ hs,← binary_image (p i) (q i) (f i) rfl,
      Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet]
    rfl
  · intro n _ hn x he
    by_cases hh : ∃ i, x i = 1
    · exact Or.inl (quiet_projection hn he hh).symm
    push Not at hh
    refine Or.inr ⟨?_,?_⟩
    · have ht : tau (fun _ : Fin n => (0 : Fin 3)) = 0 := constant_tau (a := 0) (fun _ => rfl)
      simp [hh,scaled,ht,Set.projIcc]
    · intro hx i
      have hy (j) : x j = 2 ∨ x j = 2+1 :=
        (by decide : ∀ b : Fin 3, b ≠ 1 → b = 2 ∨ b = 2+1) _ (hh j)
      exact binary_records (a := 2) hy hx i

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
