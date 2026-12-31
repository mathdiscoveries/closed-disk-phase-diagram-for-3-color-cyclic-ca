/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Seam

/-! # Continuity on the punctured parameter disk -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

theorem lambda_continuous {z : Disk} (hz : z ≠ 0) : ContinuousAt lambdaOf z := by
  have hn : ‖z.val‖ ≠ 0 := norm_ne_zero_iff.mpr fun h => hz (Subtype.ext h)
  have ht : ContinuousAt (fun w : Disk => ‖w.val‖) z :=
    continuous_subtype_val.norm.continuousAt
  exact tendsto_real_toNNReal ((continuousAt_const.sub ht).div ht hn).tendsto

theorem turn_continuous {z : Disk} (hz : z ≠ 0) :
    ContinuousAt (fun w => turn (muOf w)) z := by
  have ht : ContinuousAt (fun w : Disk => w.val * ↑(1 + (lambdaOf w : ℝ))) z := by
    exact continuous_subtype_val.continuousAt.mul
      (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.add
        (NNReal.continuous_coe.continuousAt.comp (lambda_continuous hz))))
  apply ht.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz] with w hw
  exact ((div_eq_iff (by exact_mod_cast
    (show 1 + (lambdaOf w : ℝ) ≠ 0 by positivity))).mp (polar_inverse w hw))

/-- The argument branch in muOf need not be continuous along the positive
real axis. The joint large-spike limit identifies its two sides. -/
theorem punctured_continuity {z : Disk} (hz : z ≠ 0) : ContinuousAt diskLaw z := by
  unfold ContinuousAt
  apply tendsto_of_subseq_tendsto
  intro f hf
  refine ⟨id,?_⟩
  rw [diskLaw,ite_eq_right hz]
  have ha : Tendsto (fun i => lambdaOf (f i)) atTop (𝓝 (lambdaOf z)) :=
    (lambda_continuous hz).tendsto.comp hf
  have hb : Tendsto (fun i => turn (muOf (f i))) atTop (𝓝 (turn (muOf z))) :=
    (turn_continuous hz).tendsto.comp hf
  apply (turn_law_limit (v := fun i => muOf (f i)) ha hb).congr'
  filter_upwards [hf.eventually (eventually_ne_nhds hz)] with i hi
  exact (ite_eq_right hi).symm

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
