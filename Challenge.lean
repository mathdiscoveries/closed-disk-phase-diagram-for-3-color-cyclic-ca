/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Ring.Fin
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic.NormNum

/-!
# Random cyclic automata on finite rings

The finite dynamics, the disk coordinate, the two Poisson and beta constructions
of probability laws, and the set of attainable weak limits.
-/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical

/-- Color probabilities in cyclic order, including the faces of the simplex. -/
abbrev ColorProbTriple := {p : Fin 3 → ℝ // (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}

/-- The state space for the scaled time. -/
abbrev TimePoint := Set.Icc (0 : ℝ) 1

/-- Laws with the weak topology. -/
abbrev Law := ProbabilityMeasure TimePoint

/-- The closed complex unit disk. -/
abbrev Disk := Metric.closedBall (0 : ℂ) 1

section Ring
variable {n : ℕ} [NeZero n]

/-- Synchronous nearest-neighbor update with cyclic site and color indices. -/
def step (x : Fin n → Fin 3) (i : Fin n) : Fin 3 :=
  if x (i - 1) = x i + 1 ∨ x (i + 1) = x i + 1 then x i + 1 else x i

/-- First time on a periodic orbit. -/
def tau (x : Fin n → Fin 3) : ℕ :=
  sInf {t : ℕ | ∃ s : ℕ, 0 < s ∧ step^[t+s] x = step^[t] x}

/-- Signed representative of a clockwise color difference. -/
def edge (x : Fin n → Fin 3) (i : Fin n) : ℤ :=
  if x (i + 1) = x i then 0 else if x (i + 1) = x i + 1 then 1 else -1

/-- Total signed increment, without dividing by three. -/
def winding (x : Fin n → Fin 3) : ℤ := ∑ i, edge x i

/-- Reverse the ring precisely for negative winding. -/
def oriented (x : Fin n → Fin 3) : Fin n → Fin 3 :=
  if winding x < 0 then fun i => x (-i) else x

/-- Signed sum along the integer lift, anchored at the color at site zero. -/
def height (x : Fin n → Fin 3) (i : ℤ) : ℤ :=
  let d := fun j : ℤ => edge (oriented x) (Fin.ofNat n (j % (n : ℤ)).toNat)
  ((oriented x 0).val : ℤ) + ∑ j ∈ Finset.Ico 0 i, d j - ∑ j ∈ Finset.Ico i 0, d j

/-- Order certificate shared by the projections of the three random variables. -/
theorem time_order : (0 : ℝ) ≤ 1 := zero_le_one

/-- Scaled transient, projected to the unit interval. The deterministic bound
in the transient theorem makes this projection exact for all rings of size at least three. -/
def scaled (x : Fin n → Fin 3) : TimePoint :=
  Set.projIcc 0 1 time_order (2 * (tau x : ℝ) / n)

end Ring

/-- Weak records compare with the whole infinite past. -/
def records (h : ℤ → ℤ) : Set ℤ := {i | ∀ j ≤ i, h j ≤ h i}

/-- Positive distances between consecutive records. -/
def recordGaps (h : ℤ → ℤ) : Set ℕ :=
  {r | 0 < r ∧ ∃ i ∈ records h, i + (r : ℤ) ∈ records h ∧
    ∀ j ∈ Set.Ioo i (i + (r : ℤ)), j ∉ records h}

/-- First positive return time to the height at the given site. -/
def firstReturn (h : ℤ → ℤ) (i : ℤ) : ℕ :=
  sInf {r : ℕ | 0 < r ∧ h (i + r) = h i}

/-- Longest first return from a down-step, with empty supremum zero. -/
def longestReturn (h : ℤ → ℤ) : ℕ :=
  sSup {r : ℕ | ∃ i : ℤ, h (i+1) = h i - 1 ∧ firstReturn h i = r}

/-- Normalization for the single-site mass function. -/
theorem color_sum (p : ColorProbTriple) : ∑ i, ENNReal.ofReal (p.val i) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.property.1 i), p.property.2,
    ENNReal.ofReal_one]

/-- Product normalization for the random coloring. -/
theorem iid_prob (n : ℕ) (p : ColorProbTriple) :
    IsProbabilityMeasure (Measure.pi fun _ : Fin n =>
      (PMF.ofFintype (fun i => ENNReal.ofReal (p.val i)) (color_sum p)).toMeasure) :=
  inferInstance

/-- Independent colors on the ring with the given common distribution. -/
def iidColors (n : ℕ) (p : ColorProbTriple) : ProbabilityMeasure (Fin n → Fin 3) :=
  ⟨Measure.pi fun _ : Fin n =>
    (PMF.ofFintype (fun i => ENNReal.ofReal (p.val i)) (color_sum p)).toMeasure,
    iid_prob n p⟩

/-- Normalization for the extra index at size zero. -/
theorem zero_dirac_prob : IsProbabilityMeasure (Measure.dirac (0 : TimePoint)) :=
  Measure.dirac.isProbabilityMeasure

/-- Law of the scaled transient. The dummy value at size zero only serves
to index sequences by all natural numbers. -/
def lawScaledTransient (n : ℕ) (p : ColorProbTriple) : Law :=
  if h : n = 0 then ⟨Measure.dirac 0, zero_dirac_prob⟩ else
    letI : NeZero n := ⟨h⟩
    (iidColors n p).map scaled

/-- All weak limits attainable along a full sequence of sizes. -/
abbrev LimitSpace := {ν : Law // ∃ p : ℕ → ColorProbTriple,
  Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 ν)}

/-- Winding scale. -/
def intensity (n : ℕ) (p : ColorProbTriple) : ℝ :=
  n * p.val 0 * p.val 1 * p.val 2

/-- Expected count of a least likely color. -/
def minCount (n : ℕ) (p : ColorProbTriple) : ℝ :=
  n * min (p.val 0) (min (p.val 1) (p.val 2))

/-- Spike intensity with the inclusive cutoff on the successor color. -/
def spike (n : ℕ) (p : ColorProbTriple) (a : Fin 3) : ℝ :=
  if p.val (a+1) ≤ 1/2 then n * p.val a ^ 2 * p.val (a+1) else 0

/-- Unit complex representative of the phase modulo one turn. -/
def phase (n : ℕ) (p : ColorProbTriple) : ℂ :=
  Complex.exp (↑(2 * Real.pi * ∑ a, spike n p a / (1 + spike n p a)) * Complex.I)

/-- Range certificate for the radial normalization. -/
theorem disk_bound (n : ℕ) (p : ColorProbTriple) :
    phase n p / ↑(1 + intensity n p) ∈ Metric.closedBall (0 : ℂ) 1 := by
  have h : 0 ≤ intensity n p :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (p.property.1 0))
      (p.property.1 1)) (p.property.1 2)
  rw [Metric.mem_closedBall, dist_zero_right, norm_div, phase, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (add_nonneg zero_le_one h)]
  exact div_le_self zero_le_one (le_add_of_nonneg_right h)

/-- Disk invariant of the ring size and probability triple. -/
def diskInvariant (n : ℕ) (p : ColorProbTriple) : Disk :=
  ⟨phase n p / ↑(1 + intensity n p), disk_bound n p⟩

/-- Inverse radial coordinate, used off the origin. -/
def lambdaOf (z : Disk) : ℝ≥0 := Real.toNNReal ((1 - ‖z.val‖) / ‖z.val‖)

/-- Inverse angular coordinate with the turn chosen in [0,1). -/
def muOf (z : Disk) : ℝ≥0 :=
  let θ := Int.fract (Complex.arg z.val / (2 * Real.pi))
  Real.toNNReal (θ / (1 - θ))

/-- Counts of positive steps, negative steps and spikes, before orientation. -/
abbrev Counts := ℕ × ℕ × ℕ

/-- Labels for the points conditional on the three counts. -/
abbrev Mark (k : Counts) := Fin k.1 ⊕ Fin k.2.1 ⊕ Fin k.2.2

/-- Step after orientation, encoding a spike by zero. -/
def sign (k : Counts) (i : Mark k) : ℤ :=
  let a := Sum.elim (fun _ => (1 : ℤ)) (Sum.elim (fun _ => -1) (fun _ => 0)) i
  if k.1 < k.2.1 then -a else a

/-- Directed distance in one turn, with a full turn for a return to the start.
Coincident distinct points have probability zero. -/
def arc (k : Counts) (x : Mark k → ℝ) (i j : Mark k) : ℝ :=
  let d := if k.1 < k.2.1 then x i - x j else x j - x i
  if 0 < d then d else 1 + d

/-- Signed sum strictly inside a directed arc. -/
def balance (k : Counts) (x : Mark k → ℝ) (i j : Mark k) : ℤ :=
  ∑ a, if arc k x i a < arc k x i j then sign k a else 0

/-- Maximum stopping length. Only negatives and spikes start. Both stop at a
positive step with zero interior balance, and spikes can also stop at spikes
with zero interior balance. The empty maximum in the unit interval is zero. -/
def stepSpikeMax (k : Counts) (x : Mark k → ℝ) : TimePoint :=
  ⨆ i : Mark k, if sign k i = 1 then 0 else
    ⨅ j : Mark k, if (sign k j = 1 ∨ (sign k i = 0 ∧ sign k j = 0)) then
      if balance k x i j = 0 then Set.projIcc 0 1 time_order (arc k x i j) else 1
    else 1

/-- Normalization of the uniform law on the half-open circle chart. -/
theorem circle_prob : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  ⟨(Measure.restrict_apply_univ _).trans (Real.volume_Ico.trans
    ((congrArg ENNReal.ofReal (sub_zero (1 : ℝ))).trans ENNReal.ofReal_one))⟩

/-- Product normalization conditional on all three counts. -/
theorem positions_prob (k : Counts) :
    IsProbabilityMeasure (Measure.pi (fun _ : Mark k => volume.restrict (Set.Ico (0 : ℝ) 1))) := by
  have := circle_prob
  infer_instance

/-- Conditional stopping law for independent uniform marked locations. -/
def conditionalLaw (k : Counts) : Law :=
  ProbabilityMeasure.map (⟨Measure.pi (fun _ : Mark k => volume.restrict (Set.Ico (0 : ℝ) 1)), positions_prob k⟩ :
    ProbabilityMeasure (Mark k → ℝ)) (stepSpikeMax k)

/-- Normalization of the countable mixture. -/
theorem mixture_prob (a b : ℝ≥0) :
    IsProbabilityMeasure (((poissonMeasure a).prod ((poissonMeasure a).prod (poissonMeasure b))).bind
      (fun k => (conditionalLaw k).toMeasure)) :=
  isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
    (Eventually.of_forall (fun k => (conditionalLaw k).property))

/-- Independent Poisson counts mixed with the conditional stopping laws. -/
def lawStepSpike (a b : ℝ≥0) : Law :=
  ⟨((poissonMeasure a).prod ((poissonMeasure a).prod (poissonMeasure b))).bind
    (fun k => (conditionalLaw k).toMeasure),
    mixture_prob a b⟩

/-- Largest stick fragment with zero-based coordinates. The projection fixes
every fragment for sequences in the unit cube. -/
def largestPiece (v : ℕ → ℝ) : TimePoint :=
  ⨆ j : ℕ, Set.projIcc 0 1 time_order (v j * ∏ i ∈ Finset.range j, (1 - v i))

/-- Positive shape parameters at every stick-breaking index. -/
theorem beta_prob (j : ℕ) : IsProbabilityMeasure (betaMeasure (1/2) (((j : ℝ)+1)/2)) :=
  isProbabilityMeasureBeta (by norm_num) (by positivity)

/-- Product normalization for the independent beta coordinates. -/
theorem beta_product_prob : IsProbabilityMeasure
    (Measure.infinitePi (fun j : ℕ => betaMeasure (1/2) (((j : ℝ)+1)/2))) := by
  have := beta_prob
  infer_instance

/-- Largest stick fragment for independent Beta(1/2, (j+1)/2) inputs, j starting at zero. -/
def lawLInfty : Law :=
  ProbabilityMeasure.map (⟨Measure.infinitePi (fun j : ℕ => betaMeasure (1/2) (((j : ℝ)+1)/2)), beta_product_prob⟩ :
    ProbabilityMeasure (ℕ → ℝ)) largestPiece

/-- Family indexed by the disk, including the infinite-winding center. -/
def diskLaw (z : Disk) : Law :=
  if z = 0 then lawLInfty else lawStepSpike (lambdaOf z) (muOf z)

/-- Explicit realization from the four cases of the paper's theorem on complete
explicit realization. -/
def realizingWeights (z : Disk) (n : ℕ) : Fin 3 → ℝ :=
  let a : ℝ := lambdaOf z
  let b : ℝ := muOf z
  let u : Fin 3 → ℝ := fun _ => 1/3
  if z = 0 then u
  else if a = 0 then
    if max 3 ⌈2*b⌉₊ ≤ n then ![1-b/n, b/n, 0] else ![1, 0, 0]
  else if b = 0 then
    let v := Real.sqrt (a/n)
    if max 3 ⌈9*a⌉₊ ≤ n then ![1-2*v, v, v] else u
  else
    let q := b / (a+b)
    let c := (a+b)^2 / b
    if max 3 ⌈2*c/q⌉₊ ≤ n then ![a/(a+b), q-c/n, c/n] else u

/-- Modified Bessel function of order one by its power series. -/
def besselOne (w : ℝ) : ℝ :=
  ∑' k : ℕ, (w/2)^(2*k+1) / ((k.factorial : ℝ) * (k+1).factorial)

/-- Bessel quotient with its endpoint value supplied. -/
def besselRatio (a x : ℝ) : ℝ :=
  if x = 1 then a else besselOne (2*a*Real.sqrt (1-x)) / Real.sqrt (1-x)

/-- Measurability for the independent uniform location pushforward. -/
theorem stepSpikeMax_measurable (k : Counts) : Measurable (stepSpikeMax k) := by
  have ha (i j : Mark k) : Measurable (fun x => arc k x i j) := by
    have hd : Measurable (fun x : Mark k → ℝ =>
        if k.1 < k.2.1 then x i - x j else x j - x i) := by
      split_ifs <;> fun_prop
    exact Measurable.ite (measurableSet_lt measurable_const hd) hd (measurable_const.add hd)
  have hb (i j : Mark k) : Measurable (fun x => balance k x i j) := by
    unfold balance
    apply Finset.measurable_fun_sum
    intro a _
    exact Measurable.ite (measurableSet_lt (ha i a) (ha i j)) measurable_const measurable_const
  unfold stepSpikeMax
  apply Measurable.iSup
  intro i
  split_ifs
  · exact measurable_const
  apply Measurable.iInf
  intro j
  by_cases h : sign k j = 1 ∨ (sign k i = 0 ∧ sign k j = 0)
  · simp only [ite_eq_left h]
    exact Measurable.ite (measurableSet_eq_fun (hb i j) measurable_const)
      (continuous_projIcc.measurable.comp (ha i j)) measurable_const
  · simp only [ite_eq_right h]
    exact measurable_const

/-- Measurability for the countable beta product pushforward. -/
theorem largestPiece_measurable : Measurable largestPiece := by
  unfold largestPiece
  apply Measurable.iSup
  intro i
  apply continuous_projIcc.measurable.comp
  fun_prop

/-- Theorem 1. Exact deterministic formulas, including existence of the
transient, record gap maximum and first returns, and the scaling bound. -/
theorem deterministic_transient (n : ℕ) [NeZero n] (hn : 3 ≤ n) (x : Fin n → Fin 3) :
    let h := height x
    IsLeast {t : ℕ | ∃ s : ℕ, 0 < s ∧ step^[t+s] x = step^[t] x} (tau x) ∧
    3 ∣ winding x ∧ winding (oriented x) = |winding x| ∧
    (∀ i : ℤ, h (i+1) - h i = edge (oriented x) (Fin.ofNat n (i % (n : ℤ)).toNat)) ∧
    (∀ i : ℤ, h (i+n) = h i + |winding x|) ∧
    (records h).Nonempty ∧
    (∀ i : ℤ, i + n ∈ records h ↔ i ∈ records h) ∧
    IsGreatest (recordGaps h) (sSup (recordGaps h)) ∧
    (∀ i : ℤ, h (i+1) = h i - 1 →
      IsLeast {r : ℕ | 0 < r ∧ h (i+r) = h i} (firstReturn h i) ∧ firstReturn h i ≤ n) ∧
    IsGreatest (insert 0 {r : ℕ | ∃ i : ℤ, h (i+1) = h i - 1 ∧ firstReturn h i = r})
      (longestReturn h) ∧
    tau x = sSup (recordGaps h) / 2 ∧ tau x = longestReturn h / 2 ∧
    2 * tau x ≤ n ∧ (scaled x : ℝ) = 2 * (tau x : ℝ) / n := by sorry

/-- The complex coordinate is unchanged by any cyclic relabeling. -/
theorem rotation_invariance (n : ℕ) (hn : 3 ≤ n) (p q : ColorProbTriple) (r : Fin 3)
    (hr : ∀ a, q.val a = p.val (a+r)) :
    diskInvariant n q = diskInvariant n p := by sorry

/-- The paper's theorem "Closed-disk classification".
The disk parametrizes all attainable limits homeomorphically.
For every sequence of triples and every proposed weak limit, convergence is
equivalent to convergence of the invariant to its corresponding disk point. -/
theorem three_color_cyclic_ca_closed_disk_classification :
    ∃ L : Disk ≃ₜ LimitSpace,
      (L 0 : Law) = lawLInfty ∧
      (∀ z : Disk, z ≠ 0 → (L z : Law) = lawStepSpike (lambdaOf z) (muOf z)) ∧
      (∀ (p : ℕ → ColorProbTriple) (ν : Law),
        Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 ν) ↔
        ∃ z : Disk, Tendsto (fun n => diskInvariant n (p n)) atTop (𝓝 z) ∧
          ν = (L z : Law)) := by sorry

/-- The paper's theorem "Global identifiability and disk homeomorphism".
The specified map is a homeomorphism onto its image,
with unique finite parameters and a distinct center. -/
theorem disk_identifiability :
    (∃ L : Disk ≃ₜ Set.range diskLaw, ∀ z, (L z : Law) = diskLaw z) ∧
    (∀ a b c d : ℝ≥0, lawStepSpike a b = lawStepSpike c d ↔ (a,b) = (c,d)) ∧
    (∀ a b : ℝ≥0, lawStepSpike a b ≠ lawLInfty) := by sorry

/-- The paper's proposition "Seam gluing across spike limits".
Both ends of the spike parameter give the spike-free law. -/
theorem spike_limits (a : ℝ≥0) :
    Tendsto (lawStepSpike a) (𝓝[>] 0) (𝓝 (lawStepSpike a 0)) ∧
    Tendsto (lawStepSpike a) atTop (𝓝 (lawStepSpike a 0)) := by sorry

/-- The paper's proposition "Center limit for arbitrary spike rates".
Arbitrary spike parameters are allowed at diverging winding scale. -/
theorem center_limit (a b : ℕ → ℝ≥0) (ha : Tendsto a atTop atTop) :
    Tendsto (fun k => lawStepSpike (a k) (b k)) atTop (𝓝 lawLInfty) := by sorry

/-- The paper's theorem "Complete explicit realization".
The displayed weights are probability triples at each size
and realize both the disk point and its law. -/
theorem complete_realization (z : Disk) :
    ∃ p : ℕ → ColorProbTriple, (∀ n, (p n).val = realizingWeights z n) ∧
      Tendsto (fun n => diskInvariant n (p n)) atTop (𝓝 z) ∧
      Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 (diskLaw z)) := by sorry

/-- The paper's theorem "Subsequential convergence criterion".
The same equivalence holds along every subsequence, so
each subsequential weak limit belongs to the displayed family. -/
theorem subsequence_classification (p : ℕ → ColorProbTriple) (ν : Law)
    (f : ℕ → ℕ) (hf : StrictMono f) :
    Tendsto (fun k => lawScaledTransient (f k) (p (f k))) atTop (𝓝 ν) ↔
      ∃ z : Disk, Tendsto (fun k => diskInvariant (f k) (p (f k))) atTop (𝓝 z) ∧
        ν = diskLaw z := by sorry

/-- The paper's corollary "Infinite-winding characterization".
Characterization of convergence to the center. -/
theorem infinite_winding_iff (p : ℕ → ColorProbTriple) :
    Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 lawLInfty) ↔
      Tendsto (fun n => intensity n (p n)) atTop atTop := by sorry

/-- The paper's corollary "Positive spike-free dichotomy".
Exact minimum-count condition for positive finite spike-free limits. -/
theorem spike_free_iff (p : ℕ → ColorProbTriple) (a : ℝ≥0) (ha : 0 < a) :
    Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 (lawStepSpike a 0)) ↔
      Tendsto (fun n => intensity n (p n)) atTop (𝓝 (a : ℝ)) ∧
      Tendsto (fun n => minCount n (p n)) atTop atTop := by sorry

/-- The paper's corollary "Zero-winding criterion".
Zero-winding criterion and the sufficient minimum-count condition. -/
theorem zero_winding_iff (p : ℕ → ColorProbTriple) :
    let δ : Law := ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
    lawStepSpike 0 0 = δ ∧
    (Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 δ) ↔
      Tendsto (fun n => intensity n (p n)) atTop (𝓝 0) ∧
      Tendsto (fun n => phase n (p n)) atTop (𝓝 1)) ∧
    (Tendsto (fun n => intensity n (p n)) atTop (𝓝 0) →
      Tendsto (fun n => minCount n (p n)) atTop atTop →
      Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 δ)) := by sorry

/-- The paper's proposition "Chiral zero-winding pair".
The two chiral triples give different limits despite
identically vanishing winding parameter and minimum count on the stated range. -/
theorem chiral_pair (c : ℝ≥0) (hc : 0 < c) :
    let δ : Law := ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
    ∃ p q : ℕ → ColorProbTriple,
      (∀ n : ℕ, max 3 ⌈(c : ℝ)⌉₊ ≤ n →
        (p n).val = ![1-(c : ℝ)/n, 0, (c : ℝ)/n] ∧
        (q n).val = ![1-(c : ℝ)/n, (c : ℝ)/n, 0] ∧
        intensity n (p n) = 0 ∧ intensity n (q n) = 0 ∧
        minCount n (p n) = 0 ∧ minCount n (q n) = 0) ∧
      Tendsto (fun n => lawScaledTransient n (p n)) atTop (𝓝 δ) ∧
      Tendsto (fun n => lawScaledTransient n (q n)) atTop (𝓝 (lawStepSpike 0 c)) ∧
      lawStepSpike 0 c ≠ δ := by sorry

/-- The paper's proposition "Bessel series and removable endpoint".
Convergence of the defining Bessel series and continuity of
the extended quotient up to the right endpoint. -/
theorem bessel_extension :
    (∀ w : ℝ, HasSum (fun k : ℕ =>
      (w/2)^(2*k+1) / ((k.factorial : ℝ) * (k+1).factorial)) (besselOne w)) ∧
    (∀ a : ℝ≥0, ContinuousOn (besselRatio a) (Set.Icc 0 1) ∧ besselRatio a 1 = a) := by sorry

/-- The paper's theorem "Dual atoms and interior continuity".
All atoms of a finite-parameter law and their exact masses. -/
theorem finite_atoms (a b : ℝ≥0) :
    let P := (lawStepSpike a b).toMeasure
    let l : ℝ := a
    let m : ℝ := b
    (∀ x : ℝ, x ≠ 0 → x ≠ 1 → P {t | t.val = x} = 0) ∧
    ContinuousOn (fun x : ℝ => P.real {t | t.val ≤ x}) (Set.Ioo 0 1) ∧
    P.real {0} = Real.exp (-m) * (2 * Real.exp (-l) - Real.exp (-2*l)) ∧
    0 < P.real {0} ∧
    P.real {1} = Real.exp (-2*l) * (m * Real.exp (-m) + l*m *
      ∫ x in (0 : ℝ)..1, x * Real.exp (-m*x) * besselRatio l x) ∧
    (0 < P.real {1} ↔ 0 < b) := by sorry

/-- The paper's theorem "Left-limit density at 1⁻".
Left-hand density at one, excluding the atom. -/
theorem left_density (a b : ℝ≥0) :
    let P := (lawStepSpike a b).toMeasure
    let l : ℝ := a
    let m : ℝ := b
    Tendsto (fun ε : ℝ => P.real {t | 1-ε < t.val ∧ t.val < 1} / ε) (𝓝[>] 0)
      (𝓝 (l * Real.exp (-2*l) * besselOne (2*l) + (2*l+m) * P.real {1})) := by sorry

/-- The paper's theorem "Zero-winding boundary law".
Poisson circle-spacing distribution and its upper tail. -/
theorem boundary_distribution (b : ℝ≥0) :
    let P := (lawStepSpike 0 b).toMeasure
    let m : ℝ := b
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, P.real {t | t.val ≤ x} =
      1 + ∑ j ∈ Finset.Ico 1 ⌈1/x⌉₊, (-1 : ℝ)^j * m^j * (1-j*x)^(j-1) /
        j.factorial * Real.exp (-m*j*x)) ∧
    (∀ x ∈ Set.Ico (1/2 : ℝ) 1, P.real {t | x < t.val} = m * Real.exp (-m*x)) := by sorry

/-- The paper's theorem "Central stick-breaking law, after Handa and Pitman–Yor".
The central law is atomless, gives full mass to the
open interval and has the specified upper tail through the endpoint one. -/
theorem infinite_distribution :
    let P := lawLInfty.toMeasure
    P {t | 0 < t.val ∧ t.val < 1} = 1 ∧
    (∀ x : ℝ, P {t | t.val = x} = 0) ∧
    Continuous (fun x : ℝ => P.real {t | t.val ≤ x}) ∧
    (∀ x ∈ Set.Icc (1/2 : ℝ) 1,
      P.real {t | x < t.val} = 2 / Real.pi * Real.sqrt ((1-x)/x)) := by sorry

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
