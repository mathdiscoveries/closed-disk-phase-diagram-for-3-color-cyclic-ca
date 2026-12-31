/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.ArcAdd

/-! # Comparison after inserting a dense set of spikes -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

theorem sign_cases (k : Counts) (i : Mark k) :
    sign k i = -1 ∨ sign k i = 0 ∨ sign k i = 1 := by
  rcases i with i|i|i <;> simp [sign] <;> omega

/-- A spike followed immediately by a down-step can stop just after the
matching up-step. The two short end arcs account for the error. -/
theorem spike_upper {k : Counts} {x : Mark k → ℝ}
    (hx : ∀ i, x i ∈ Set.Ico (0:ℝ) 1) (hi : Function.Injective x)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (hneg : ∀ i, sign k i = -1 → ∃ j, sign k j = 1 ∧ balance k x i j = 0 ∧ arc k x i j ≤ t)
    (hsep : ∀ i j, sign k i ≠ 0 → sign k j ≠ 0 → ε ≤ arc k x i j)
    (hdense : ∀ i, ∃ j, sign k j = 0 ∧ arc k x i j ≤ ε) :
    (stepSpikeMax k x).val ≤ t + 2*ε := by
  by_cases hu : 1 ≤ t + 2*ε
  · exact (stepSpikeMax k x).property.2.trans hu
  apply (stop_le hx (by linarith) (lt_of_not_ge hu)).mpr
  intro i hsi
  rcases sign_cases k i with hs|hs|hs
  · obtain ⟨j,hj,hb,ha⟩ := hneg i hs
    exact ⟨j,Or.inl hj,hb,by linarith⟩
  · obtain ⟨j,_,hm⟩ := Finset.exists_min_image Finset.univ (arc k x i) ⟨i,Finset.mem_univ _⟩
    have ha : arc k x i j ≤ ε := by
      obtain ⟨a,_,hd⟩ := hdense i
      exact (hm a (Finset.mem_univ _)).trans hd
    have hb : balance k x i j = 0 := by
      exact Finset.sum_eq_zero fun a h => ite_eq_right (not_lt_of_ge (hm a h))
    rcases sign_cases k j with hj|hj|hj
    · obtain ⟨b,hb',hjb,hjb'⟩ := hneg j hj
      obtain ⟨c,hc,hbc⟩ := hdense b
      have hz : balance k x b c = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        split_ifs with h
        · by_contra hn
          exact (hsep b a (by omega) hn).not_gt (h.trans_le hbc)
        rfl
      have h1 : arc k x i j + arc k x j b ≤ 1 := by linarith
      have h2 := arc_compose hx i j b h1
      have h3 : arc k x i b + arc k x b c ≤ 1 := by linarith
      refine ⟨c,Or.inr ⟨hs,hc⟩,?_,by rw [arc_compose hx i b c h3]; linarith⟩
      rw [balance_compose hx hi i b c h3,balance_compose hx hi i j b h1,hb,hj,hjb,hb',hz]
      norm_num
    · exact ⟨j,Or.inr ⟨hs,hj⟩,hb,by linarith⟩
    exact ⟨j,Or.inl hj,hb,by linarith⟩
  exact (hsi hs).elim

variable {m n q : ℕ}

/-- Inclusion of the signed labels into the configuration with q spikes. -/
def signedIn (q : ℕ) : Mark (m,n,0) → Mark (m,n,q) :=
  Sum.map id (Sum.map id Fin.elim0)

theorem signed_sign (i : Mark (m,n,0)) :
    sign (m,n,q) (signedIn q i) = sign (m,n,0) i ∧ sign (m,n,0) i ≠ 0 := by
  rcases i with i|i|i
  · simp [signedIn,sign]; split <;> norm_num
  · simp [signedIn,sign]; split <;> norm_num
  exact Fin.elim0 i

theorem signed_range (i : Mark (m,n,q)) (hi : sign (m,n,q) i ≠ 0) :
    ∃ j : Mark (m,n,0), signedIn q j = i := by
  rcases i with i|i|i
  · exact ⟨.inl i,rfl⟩
  · exact ⟨.inr (.inl i),rfl⟩
  simp [sign] at hi

theorem signed_balance (x : Mark (m,n,q) → ℝ) (i j : Mark (m,n,0)) :
    balance (m,n,q) x (signedIn q i) (signedIn q j) =
    balance (m,n,0) (x ∘ signedIn q) i j := by
  simp [balance,Fintype.sum_sum_type,sign,arc,signedIn]
  rfl

theorem signed_stops {x : Mark (m,n,q) → ℝ}
    (hx : ∀ i, x i ∈ Set.Ico (0:ℝ) 1) {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    (stepSpikeMax (m,n,0) (x ∘ signedIn q)).val ≤ t ↔
    ∀ i, sign (m,n,q) i = -1 → ∃ j, sign (m,n,q) j = 1 ∧
      balance (m,n,q) x i j = 0 ∧ arc (m,n,q) x i j ≤ t := by
  rw [stop_le (x := x ∘ signedIn q) (fun i => hx (signedIn q (m := m) (n := n) i)) ht hu]
  constructor
  · intro h i hs
    obtain ⟨i,rfl⟩ := signed_range i (by omega)
    rw [(signed_sign i).1] at hs
    obtain ⟨j,hj,hb,ha⟩ := h i (by omega)
    refine ⟨signedIn q j,?_,by rw [signed_balance]; exact hb,ha⟩
    rw [(signed_sign j).1]
    omega
  intro h i hs
  obtain ⟨hi,hne⟩ := signed_sign (q := q) i
  have hc := sign_cases (m,n,0) i
  obtain ⟨j,hj,hb,ha⟩ := h (signedIn q i) (by omega)
  obtain ⟨j,rfl⟩ := signed_range j (by omega)
  rw [signed_balance] at hb
  exact ⟨j,Or.inl ((signed_sign j).1.symm.trans hj),hb,ha⟩

theorem signed_lower {x : Mark (m,n,q) → ℝ}
    (hx : ∀ i, x i ∈ Set.Ico (0:ℝ) 1) :
    (stepSpikeMax (m,n,0) (x ∘ signedIn q)).val ≤ (stepSpikeMax (m,n,q) x).val := by
  let t := stepSpikeMax (m,n,q) x
  by_cases ht : t.val < 1
  · apply (signed_stops hx t.property.1 ht).mpr
    intro i hi
    obtain ⟨j,hj,hb,ha⟩ := (stop_le hx t.property.1 ht).mp le_rfl i (by omega)
    exact ⟨j,by omega,hb,ha⟩
  exact (stepSpikeMax _ _).property.2.trans (le_of_not_gt ht)

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
