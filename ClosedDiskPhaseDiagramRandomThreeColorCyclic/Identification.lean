/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.OneAtom
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Stick
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.BesselGrowth
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Polar

/-! # Recovering the finite parameters from endpoint statistics -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


/-- Remove the spike rate from the zero atom by exponential rescaling. -/
theorem scaled_atom (a b : ℝ≥0) :
    (lawStepSpike a b).toMeasure.real {0} * Real.exp (2*a+b) = 2*Real.exp a - 1 := by
  rw [zero_atom]
  calc
    _ = 2*Real.exp (-(b:ℝ) + -a + (2*a+b)) - Real.exp (-(b:ℝ) + -2*a + (2*a+b)) := by
      simp only [Real.exp_add]; ring
    _ = _ := by ring_nf; rw [Real.exp_zero]; ring

theorem rate_order {a b c d : ℝ≥0} (h : lawStepSpike a b = lawStepSpike c d)
    (hac : a < c) : 2*(a:ℝ)+b < 2*(c:ℝ)+d := by
  have hi : 2*Real.exp a - 1 < 2*Real.exp c - 1 := by
    have := Real.exp_lt_exp.mpr (show (a:ℝ) < c from hac)
    linarith
  rw [← scaled_atom a b,← scaled_atom c d,h] at hi
  exact Real.exp_lt_exp.mp (lt_of_mul_lt_mul_left hi measureReal_nonneg)

theorem spike_unique {a b d : ℝ≥0} (h : lawStepSpike a b = lawStepSpike a d) : b = d := by
  have hi := scaled_atom a b
  rw [h,← scaled_atom a d] at hi
  exact NNReal.coe_injective (add_left_cancel (Real.exp_injective
    (mul_left_cancel₀ (zero_atom_pos a d).ne' hi)))

theorem spike_free_order {a c : ℝ≥0} (hac : a < c) :
    (lawStepSpike c 0).toMeasure.real {0} < (lawStepSpike a 0).toMeasure.real {0} := by
  have he (r : ℝ) : Real.exp (-2*r) = Real.exp (-r)^2 := by
    rw [sq,← Real.exp_add]; congr 1; ring
  rw [zero_atom,zero_atom,he,he]
  simp only [NNReal.coe_zero, neg_zero,Real.exp_zero,one_mul]
  have hl := Real.exp_lt_exp.mpr (neg_lt_neg (show (a:ℝ) < c from hac))
  have hu := Real.exp_le_one_iff.mpr (neg_nonpos.mpr a.property)
  nlinarith! [mul_pos (sub_pos.mpr hl)
    (show 0 < 2 - Real.exp (-a) - Real.exp (-c) by linarith!)]

theorem spike_free_unique {a b c : ℝ≥0} (h : lawStepSpike a 0 = lawStepSpike c b) :
    a = c ∧ b = 0 := by
  have hb : b = 0 := by
    have hi := (one_atom_iff a 0)
    rw [h,one_atom_iff] at hi
    exact le_antisymm (not_lt.mp (fun h => (lt_irrefl _) (hi.mp h))) bot_le
  subst b
  refine ⟨?_,rfl⟩
  rcases lt_trichotomy a c with h'|h'|h'
  · have hi := spike_free_order h'; rw [h] at hi; exact (lt_irrefl _ hi).elim
  · exact h'
  · have hi := spike_free_order h'; rw [h] at hi; exact (lt_irrefl _ hi).elim

/-- At fixed law, the endpoint density expression separates unequal winding rates. -/
theorem density_order {a b c d : ℝ≥0} (h : lawStepSpike a b = lawStepSpike c d)
    (hac : a < c) :
    (a:ℝ) * Real.exp (-2*a) * besselOne (2*a) +
        (2*a+b) * (lawStepSpike a b).toMeasure.real {1} <
    (c:ℝ) * Real.exp (-2*c) * besselOne (2*c) +
        (2*c+d) * (lawStepSpike c d).toMeasure.real {1} := by
  have hb : 0 < b := by
    by_contra! hn
    have he : b = 0 := le_antisymm hn bot_le
    subst b
    exact hac.ne (spike_free_unique h).1
  rw [← h]
  exact add_lt_add_of_le_of_lt (endpoint_mono a.property c.property hac.le)
    (mul_lt_mul_of_pos_right (rate_order h hac) ((one_atom_iff a b).mpr hb))

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
