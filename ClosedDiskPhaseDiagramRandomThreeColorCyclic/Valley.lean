/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.FiveSites
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Summit
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Transient

/-! # Five loops force an interval without weak records -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

open Fin.CommRing

theorem valley {n m : ℕ} [NeZero n] [NeZero m] {x : Fin n → Fin 3}
    (hm : 5*m ≤ n) {a : Fin 3} {v : ℤ}
    (hx : ∀ i : Fin 5, downLoop a (x ∘ fiveSites hm i) ∧
      (if i = 2 then excess (x ∘ fiveSites hm i) ≤ v else v ≤ excess (x ∘ fiveSites hm i))) :
    ∃ b : ℤ, ∀ j : ℤ, b ≤ j → j < b+m → j ∉ records (height x) := by
  obtain ⟨H,hh,ho⟩ := raw_height x
  obtain ⟨l0,r0,d0,u0,p0⟩ := summit hh 0 1 (by decide) (fiveSites hm 0)
    (fun j => by rw [five_at]; congr 1; norm_num) (hx 0).1
  obtain ⟨l1,r1,d1,u1,p1⟩ := summit hh m 1 (by decide) (fiveSites hm 1)
    (fun j => by rw [five_at]; congr 1; norm_num) (hx 1).1
  obtain ⟨l2,r2,d2,u2,p2⟩ := summit hh (2*m) 1 (by decide) (fiveSites hm 2)
    (fun j => by rw [five_at]; congr 1; norm_num) (hx 2).1
  obtain ⟨l3,r3,d3,u3,p3⟩ := summit hh (4*m-1) (-1) (by decide) (fiveSites hm 3)
    (fun j => by rw [five_at]; congr 1; norm_num; ring) (hx 3).1
  obtain ⟨l4,r4,d4,u4,p4⟩ := summit hh (5*m-1) (-1) (by decide) (fiveSites hm 4)
    (fun j => by rw [five_at]; congr 1; norm_num; ring) (hx 4).1
  have e0 := glue_height hh r0 l1 (by ring)
  have e1 := glue_height hh r1 l2 (by ring)
  have e2 := glue_height hh r2 r3 (by ring)
  have e3 := glue_height hh l3 r4 (by ring)
  have h0 := (hx 0).2
  have h2 := (hx 2).2
  have h4 := (hx 4).2
  norm_num at h0 h2 h4
  have hm' := NeZero.pos m
  rcases ho with ho|ho
  · obtain ⟨i,hi⟩ := p0
    refine ⟨2*m,?_⟩
    intro j hj hk hr
    have hu := u2 ⟨(j-2*m).toNat,by omega⟩
    rw [show (2*(m:ℤ)+1*((j-2*m).toNat:ℤ)) = j by omega] at hu
    have hle : H (0+1*i.val) ≤ H j := by rw [ho]; exact hr _ (by omega)
    omega
  obtain ⟨i,hi⟩ := p4
  refine ⟨1-3*m,?_⟩
  intro j hj hk hr
  have hu := u2 ⟨(-j-2*m).toNat,by omega⟩
  rw [show (2*(m:ℤ)+1*((-j-2*m).toNat:ℤ)) = -j by omega] at hu
  have hle : H (5*m-1+ -1*i.val) ≤ H (-j) := by
    rw [ho]
    dsimp only
    rw [neg_neg]
    exact hr _ (by omega)
  omega

theorem valley_time {n m : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n → Fin 3)
    (hv : ∃ b : ℤ, ∀ j : ℤ, b ≤ j → j < b+m → j ∉ records (height x)) :
    m ≤ 2 * tau x := by
  obtain ⟨j,hj⟩ := hv
  obtain ⟨a,b,ha,hb,ar,br,_,_,hg⟩ :=
    around (NeZero.pos n) (abs_nonneg _) (height_period x) j
  obtain ⟨_,_,_,_,_,_,_,hs,_,_,ht,_,_,_⟩ := deterministic_transient n hn x
  have hu := hs.2 hg
  have hl : j+m ≤ b := le_of_not_gt fun h => hj b hb.le h br
  by_cases hm : m = 0
  · omega
  have hl' : a < j := lt_of_not_ge fun h => hj a h (by omega) ar
  omega

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
