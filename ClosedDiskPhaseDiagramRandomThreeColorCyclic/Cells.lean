/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Binary
public import ClosedDiskPhaseDiagramRandomThreeColorCyclic.Gaps

/-! # Discretizing independent uniform points on a ring -/

@[expose] public section
noncomputable section
namespace ClosedDiskPhaseDiagramRandomThreeColorCyclic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Classical


open Fin.CommRing
variable {n m : ℕ} [NeZero n]

/-- The left-closed mesh cell labelled by a site. -/
def cell (i : Fin n) : Set ℝ := Set.Ico ((i.val:ℝ)/n) ((i.val+1:ℝ)/n)

theorem cell_bounds {i : Fin n} {x : ℝ} (hx : x ∈ cell i) :
    i.val ≤ x * (n:ℝ) ∧ x * (n:ℝ) < i.val + 1 :=
  ⟨(div_le_iff₀ (by exact_mod_cast NeZero.pos n)).mp hx.1, (lt_div_iff₀ (by exact_mod_cast NeZero.pos n)).mp hx.2⟩

theorem cells_cover (n : ℕ) [NeZero n] {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) :
    ∃ i : Fin n, x ∈ cell i := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h : 0 ≤ x*n := mul_nonneg hx.1 hn.le
  have hl : ⌊x*n⌋₊ < n := (Nat.floor_lt h).mpr (mul_lt_of_lt_one_left hn hx.2)
  exact ⟨⟨_,hl⟩, (div_le_iff₀ hn).mpr (Nat.floor_le h),
    (lt_div_iff₀ hn).mpr (Nat.lt_floor_add_one _)⟩

omit [NeZero n] in
theorem cell_mono {i j : Fin n} {x y : ℝ} (hx : x ∈ cell i) (hy : y ∈ cell j)
    (h : i.val < j.val) : x < y :=
  hx.2.trans_le ((div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)).trans hy.1)

theorem cell_arc {g : Mark (0,0,m) → ℝ} {u : Mark (0,0,m) → Fin n}
    (hu : ∀ i, g i ∈ cell (u i)) (hi : Function.Injective u) (i j : Mark (0,0,m)) :
    |(forwardSteps (u i) (u j) : ℝ) / n - arc (0,0,m) g i j| ≤ 1/n := by
  obtain ⟨hi₁,hi₂⟩ := cell_bounds (hu i)
  obtain ⟨hj₁,hj₂⟩ := cell_bounds (hu j)
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have he : 0 < g j - g i ↔ (u i).val < (u j).val := by
    rw [sub_pos]
    constructor
    · intro h
      rcases lt_trichotomy (u i).val (u j).val with hl|hl|hl
      · exact hl
      · exact (h.ne (congrArg g (hi (Fin.ext hl)))).elim
      exact (h.not_ge (cell_mono (hu j) (hu i) hl).le).elim
    exact cell_mono (hu i) (hu j)
  simp only [forwardSteps,arc,lt_self_iff_false,ite_false,he]
  split_ifs with h
  · rw [Nat.cast_sub h.le,abs_le]
    constructor <;> field_simp <;> linarith
  rw [Nat.cast_sub (by omega), Nat.cast_add,abs_le]
  constructor <;> field_simp <;> linarith

theorem separated_cells {ι : Type} [Fintype ι] (g : ι → ℝ) (hi : Function.Injective g) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ι → Fin n, (∀ i, g i ∈ Set.Ico
      ((u i).val / (n:ℝ)) (((u i).val+1:ℝ)/n)) →
      ∀ i j, i ≠ j → (u i).val + 1 < (u j).val ∨ (u j).val + 1 < (u i).val := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ i j, i ≠ j → (2:ℝ)/n < |g i-g j| := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · simp [hij]
    exact ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).eventually
      (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr (hi.ne hij))))).mono fun _ h _ => h
  filter_upwards [he,eventually_gt_atTop 0] with n h hn u hu i j hij
  let : NeZero n := ⟨hn.ne'⟩
  have ht := (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp (h i j hij)
  obtain ⟨ha,hb⟩ := cell_bounds (i := u i) (hu i)
  obtain ⟨hc,hd⟩ := cell_bounds (i := u j) (hu j)
  by_contra! h'
  have hl : ((u j).val : ℝ) ≤ (u i).val + 1 := by exact_mod_cast h'.1
  have hr : ((u i).val : ℝ) ≤ (u j).val + 1 := by exact_mod_cast h'.2
  rw [← abs_of_pos (by positivity : (0:ℝ) < n)] at ht
  rw [← abs_mul] at ht
  rcases lt_abs.mp ht with h|h <;> linarith

end ClosedDiskPhaseDiagramRandomThreeColorCyclic
