/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.RareWeights
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Windows
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.DensityDomination

/-! # Poisson weights from the avoidance and placement bounds -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem void_lower_limit {f : ℕ → ℕ} [∀ i, NeZero (f i)] {p : ℕ → ColorProbTriple}
    (hf : Tendsto f atTop atTop) (a b : ℝ≥0)
    (hi : Tendsto (fun i => intensity (f i) (p i)) atTop (𝓝 (a:ℝ)))
    (hb : Tendsto (fun i => (f i:ℝ)*((p i).val 1 ^ 2 * (p i).val 2)) atTop (𝓝 (b:ℝ)))
    (hd : Tendsto (fun i => (f i:ℝ)*(p i).val 1*(p i).val 2^2) atTop (𝓝 0)) :
    ∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 (Real.exp (-(2*(a:ℝ)+b)))) ∧
    ∀ᶠ i in atTop, w i ≤ (iidColors (f i) (p i)).toMeasure.real {x | ∀ j, ¬ marked x j} := by
  let r (i : ℕ) := 2 * ((p i).val 0 * (p i).val 1 * (p i).val 2) +
    (p i).val 1 ^ 2 * (p i).val 2 + 2 * (p i).val 1 * (p i).val 2 ^ 2
  have hr : Tendsto (fun i => (f i:ℝ)*r i) atTop (𝓝 (2*(a:ℝ)+b)) := by
    have ht := ((hi.const_mul 2).add hb).add (hd.const_mul 2)
    rw [mul_zero,add_zero] at ht
    exact ht.congr fun i => by unfold intensity r; ring
  have hr' : Tendsto r atTop (𝓝 0) := by
    apply (hr.div_atTop (tendsto_natCast_atTop_atTop.comp hf)).congr
    intro i
    exact mul_div_cancel_left₀ _ (by exact_mod_cast (NeZero.ne (f i)))
  let q (i) := r i / (1-8*r i)
  have ht : Tendsto (fun i => (f i:ℝ)*q i) atTop (𝓝 (2*(a:ℝ)+b)) := by
    have h := hr.div (tendsto_const_nhds (x := (1:ℝ)) |>.sub (hr'.const_mul 8)) (by norm_num)
    rw [mul_zero,sub_zero,div_one] at h
    exact h.congr fun i => mul_div_assoc _ _ _
  have hs := hr'.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))
  have hq : ∀ᶠ i in atTop, q i ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [hs] with i h
    change r i < 1/16 at h
    have hp : 0 ≤ r i := by
      have := (p i).property.1 0
      have := (p i).property.1 1
      have := (p i).property.1 2
      unfold r
      positivity
    exact ⟨div_nonneg hp (by linarith), (div_le_one (by linarith : 0 < 1-8*r i)).mpr (by linarith)⟩
  refine ⟨fun i => (1-q i)^(f i),void_power (c := ⟨2*(a:ℝ)+b,by positivity⟩) hf hq ht,?_⟩
  filter_upwards [hf.eventually (eventually_ge_atTop 3),hs] with i hn h
  exact void_bound (p i) hn (r i) rfl (le_of_lt h)

theorem placement_weight_limit {f : ℕ → ℕ} {p : ℕ → ColorProbTriple} (a b : ℝ≥0)
    (hi : Tendsto (fun i => intensity (f i) (p i)) atTop (𝓝 (a:ℝ)))
    (hb : Tendsto (fun i => (f i:ℝ)*((p i).val 1 ^ 2 * (p i).val 2)) atTop (𝓝 (b:ℝ)))
    (hd : Tendsto (fun i => (p i).val 2) atTop (𝓝 0))
    {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 (Real.exp (-(2*(a:ℝ)+b))))) (k : Counts) :
    Tendsto (fun i => ENNReal.ofReal
      (((f i:ℝ)*((p i).val 0 * (p i).val 1 * (p i).val 2))^(k.1+k.2.1) *
      ((f i:ℝ)*((p i).val 1 ^ 2 * (p i).val 2))^k.2.2 *
      (w i - Fintype.card (Mark k) * ((p i).val 2+(p i).val 2)) /
      ((k.1.factorial * (k.2.1.factorial * k.2.2.factorial) : ℕ):ℝ)))
      atTop (𝓝 (ENNReal.ofReal (countMass a b k))) := by
  apply ENNReal.tendsto_ofReal
  have he : countMass a b k =
      (a:ℝ)^(k.1+k.2.1) * (b:ℝ)^k.2.2 * Real.exp (-(2*(a:ℝ)+b)) /
      ((k.1.factorial * (k.2.1.factorial * k.2.2.factorial) : ℕ):ℝ) := by
    simp only [countMass,poissonMeasure_real_singleton,pow_add,Nat.cast_mul,
      show -(2*(a:ℝ)+b) = -a + (-a + -(b:ℝ)) by ring,Real.exp_add]
    ring
  rw [he]
  have h := hw.sub ((hd.add hd).const_mul (Fintype.card (Mark k):ℝ))
  rw [add_zero,mul_zero,sub_zero] at h
  simp only [intensity,mul_assoc] at hi
  simpa only [mul_assoc] using
    ((((hi.pow (k.1+k.2.1)).mul (hb.pow k.2.2)).mul h).div_const
      ((k.1.factorial * (k.2.1.factorial * k.2.2.factorial) : ℕ):ℝ))

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
