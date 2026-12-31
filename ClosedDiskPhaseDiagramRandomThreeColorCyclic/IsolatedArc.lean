/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Separated

/-! # Isolation of a single directed arc longer than one minus epsilon -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


theorem isolated_arc {k : Counts} {x : Mark k → ℝ} (hx : ∀ i, x i ∈ Set.Ico (0:ℝ) 1)
    (hi : Function.Injective x) (p : Mark k) (j : {l // l ≠ p})
    {ε : ℝ} (he : 0 < ε) (hu : ε < 1/4)
    (hj : 1 - ε < arc k x p j.val)
    (hc : clearCut j ε (fun l => arc k x p l.val)) :
    ∀ a b, a ≠ b → 1-ε < arc k x a b → a = p ∧ b = j.val := by
  have hcut (a : Mark k) (ha : a ≠ p) (haj : a ≠ j.val) :
      2*ε < arc k x p a ∧ arc k x p a < 1-2*ε :=
    hc.1 ⟨a,ha⟩ (fun h => haj (congrArg Subtype.val h))
  have hsep (a b : Mark k) (ha : a ≠ p) (hb : b ≠ p) (hab : a ≠ b) :
      ε < |arc k x p a - arc k x p b| := by
    by_cases haj : a = j.val
    · subst a
      exact lt_of_lt_of_le (by linarith [hcut b hb hab.symm])
        (le_abs_self (arc k x p j.val - arc k x p b))
    by_cases hbj : b = j.val
    · subst b
      exact lt_of_lt_of_le (by linarith [hcut a ha haj])
        (neg_le_abs (arc k x p a - arc k x p j.val))
    exact lt_trans (by linarith : ε < 2*ε)
      (hc.2 ⟨a,ha⟩ ⟨b,hb⟩ (fun h => haj (congrArg Subtype.val h))
        (fun h => hbj (congrArg Subtype.val h)) (fun h => hab (congrArg Subtype.val h)))
  have hmin (a : Mark k) (ha : a ≠ p) : ε < arc k x p a := by
    by_cases haj : a = j.val
    · rw [haj]; linarith
    linarith [hcut a ha haj]
  intro a b hab hl
  by_cases ha : a = p
  · subst a
    exact ⟨rfl,by by_contra hj'; linarith [hcut b hab.symm hj']⟩
  have hlt := (arc_order k x hx hi a).2 b hab.symm
  have hpa := (arc_order k x hx hi p).2 a ha
  rcases arc_split hx p a b with hs|hs
  · linarith [hmin a ha,(arc_bounds hx p b).2]
  have hb : b ≠ p := by
    rintro rfl
    rw [show arc k x b b = 1 by simp [arc]] at hs
    linarith
  exact False.elim ((not_lt.mpr (le_of_lt (abs_lt.mpr ⟨by linarith,by linarith⟩)))
    (hsep a b ha hb hab))

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
