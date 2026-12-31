/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Quad

/-! # Switching the first circuit to force nonzero winding -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing
variable {k : ℕ} (a : Fin 3)
local notation "N" => (4*(k+2))

/-- Switch the interior sites of a specified quadruple. -/
def flipQuad (j : Fin (k+2)) : Equiv.Perm (Fin N) :=
  Equiv.swap (quad j 1) (quad j 2)

theorem flip_other {j l : Fin (k+2)} (h : l ≠ j) (x : Fin N → Fin 3) :
    (x ∘ flipQuad j) ∘ quad l = x ∘ quad l := by
  funext i
  have hn (s) : quad l i ≠ quad j s := fun he =>
    h (congrArg Prod.fst (quad_inj (a₁ := (l,i)) (a₂ := (j,s)) he))
  exact congrArg x (Equiv.swap_apply_of_ne_of_ne (hn 1) (hn 2))

theorem flip_forward (j : Fin (k+2)) (x : Fin N → Fin 3)
    (hx : x ∘ quad j = ![a,a+1,a+2,a]) :
    winding (x ∘ flipQuad j) = winding x - 6 := by
  have he (r : Fin 4) : ((4*j.val+r.val:ℕ) : Fin N) = quad j r := by
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    rfl
  have hh (r : Fin 4) : x ((4*j.val+r.val:ℕ) : Fin N) = ![a,a+1,a+2,a] r :=
    (congrArg x (he r)).trans (congrFun hx r)
  unfold flipQuad
  rw [← he 1,← he 2]
  exact switch_sum x (4*j.val) (by omega) a (hh 0) (hh 1) (hh 2) (hh 3)

theorem flip_word (j : Fin (k+2)) (x : Fin N → Fin 3) :
    (x ∘ flipQuad j) ∘ quad j =
      ![x (quad j 0),x (quad j 2),x (quad j 1),x (quad j 3)] := by
  have hn (r s : Fin 4) (h : r ≠ s) : quad j r ≠ quad j s :=
    fun he => h (congrArg Prod.snd (quad_inj (a₁ := (j,r)) (a₂ := (j,s)) he))
  funext i
  fin_cases i <;> norm_num [flipQuad,Equiv.swap_apply_def,hn 0 1 (by decide),
    hn 0 2 (by decide),hn 2 1 (by decide),hn 3 1 (by decide),hn 3 2 (by decide)]

theorem flip_circuit (j : Fin (k+2)) (x : Fin N → Fin 3) (hx : x ∘ quad j ∈ circuits a)
    (hz : winding x = 0) :
    (x ∘ flipQuad j) ∘ quad j ∈ circuits a ∧ winding (x ∘ flipQuad j) ≠ 0 := by
  rcases hx with h|h
  · have hd := flip_forward a j x h
    have hh (r) : x (quad j r) = ![a,a+1,a+2,a] r := congrFun h r
    rw [flip_word,hh,hh,hh,hh,hd,hz]
    exact ⟨Or.inr rfl,by decide⟩
  · have hh (r) : x (quad j r) = ![a,a+2,a+1,a] r := congrFun h r
    have he : (x ∘ flipQuad j) ∘ quad j = ![a,a+1,a+2,a] := by
      rw [flip_word,hh,hh,hh,hh]; rfl
    have hd := flip_forward a j _ he
    have hs : (x ∘ flipQuad j) ∘ flipQuad j = x := by
      funext i; simp [flipQuad]
    rw [hs,hz] at hd
    exact ⟨Or.inl he,by omega⟩

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
