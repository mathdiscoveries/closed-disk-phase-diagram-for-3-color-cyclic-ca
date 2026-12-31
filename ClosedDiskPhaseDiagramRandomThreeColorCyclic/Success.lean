/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Screen
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.StickMoments

/-! # A finite stopping test on independent beta fragments -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace Ladder
open Real Finset

local notation "B" => (fun j : ℕ => betaMeasure (1/2) (((j:ℝ)+1)/2))
local notation "Q" => Measure.infinitePi B
attribute [local instance] beta_prob

/-- Starting at coordinate k, inspect l breaks. The current maximum is a and
the unbroken length is b. The final maximum must have margin 4η in U and
the remaining length must be below that maximum plus η. -/
def success (U : Set TimePoint) (η : ℝ) (k : ℕ) : ℕ → ℝ → ℝ → (ℕ → ℝ) → Prop
  | 0, a, b, _ => b < a + η ∧ ∀ t : TimePoint, t ∉ U → 4*η ≤ |a - t.val|
  | l+1, a, b, v => success U η (k+1) l (max a (b*v k)) (b*(1-v k)) v

theorem success_meas {Ω : Type} [MeasurableSpace Ω] (U : Set TimePoint) (η : ℝ)
    (k l : ℕ) {a b : Ω → ℝ} {v : Ω → ℕ → ℝ} (ha : Measurable a)
    (hb : Measurable b) (hv : Measurable v) :
    MeasurableSet {ω | success U η k l (a ω) (b ω) (v ω)} := by
  induction l generalizing k a b with
  | zero =>
    have hc : IsClosed {x : ℝ | ∀ t : TimePoint, t ∉ U → 4*η ≤ |x - t.val|} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop)
    exact (measurableSet_lt hb (ha.add_const η)).inter (hc.measurableSet.preimage ha)
  | succ l ih =>
    simp only [success]
    exact ih (k+1) (ha.max (hb.mul ((measurable_pi_apply k).comp hv)))
      (hb.mul (measurable_const.sub ((measurable_pi_apply k).comp hv)))

theorem fresh_coordinate (k : ℕ) : MeasurePreserving
    (fun p : ℝ × (ℕ → ℝ) => Function.update p.2 k p.1) ((B k).prod Q) Q := by
  have hm : Measurable (fun p : ℝ × (ℕ → ℝ) => Function.update p.2 k p.1) := by
    apply Measurable.of_eval
    intro i
    by_cases h : i = k
    · subst i; simp; fun_prop
    simp only [Function.update_of_ne h]; fun_prop
  refine ⟨hm,Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  have he : (fun p : ℝ × (ℕ → ℝ) => Function.update p.2 k p.1) ⁻¹' (Set.pi (↑s) t) =
      (if k ∈ s then t k else Set.univ) ×ˢ Set.pi (↑(s.erase k)) t := by
    ext p
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_prod,mem_coe,mem_erase]
    constructor
    · intro h
      constructor
      · split
        · rename_i hk; simpa using h k hk
        exact Set.mem_univ _
      intro i hi
      simpa [Function.update_of_ne hi.1] using h i hi.2
    rintro ⟨ha,hb⟩ i hi
    by_cases h : i = k
    · subst i; simpa [hi] using ha
    rw [Function.update_of_ne h]
    exact hb i ⟨h,hi⟩
  rw [he,Measure.prod_prod,Measure.infinitePi_pi _ (fun i _ => ht i)]
  split
  · rename_i hk; exact mul_prod_erase s (fun i => B i (t i)) hk
  rename_i hk
  rw [erase_eq_of_notMem hk,measure_univ,one_mul]

theorem success_update (U : Set TimePoint) (η : ℝ) (k l : ℕ) (a b : ℝ)
    {i : ℕ} (hi : i < k) (x : ℝ) (v : ℕ → ℝ) :
    success U η k l a b (Function.update v i x) ↔ success U η k l a b v := by
  induction l generalizing k a b with
  | zero => simp [success]
  | succ l ih =>
    rw [success,success,Function.update_of_ne hi.ne']
    exact ih _ _ _ (by omega)

theorem success_step (U : Set TimePoint) (η : ℝ) (k l : ℕ) (a b : ℝ) :
    (Q {v | success U η k (l+1) a b v}) =
      ∫⁻ x, Q {v | success U η (k+1) l (max a (b*x)) (b*(1-x)) v} ∂B k := by
  have hs : MeasurableSet {v | success U η k (l+1) a b v} :=
    success_meas U η k (l+1) measurable_const measurable_const measurable_id
  rw [← (fresh_coordinate k).measure_preimage hs.nullMeasurableSet,
    Measure.prod_apply (hs.preimage (fresh_coordinate k).measurable)]
  congr 1
  funext x
  congr 1
  ext v
  simp only [Set.mem_preimage,Set.mem_ofPred_eq,success,Function.update_self]
  exact success_update _ _ _ _ _ _ (Nat.lt_succ_self k) _ _

end Ladder

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
