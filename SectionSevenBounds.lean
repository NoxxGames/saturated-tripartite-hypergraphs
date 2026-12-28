module

public import BoundCounts
public import BoundMeans

@[expose] public section

/-! # Section 7. Lower bounds at a prescribed number of nonsingleton rows

The chart hypotheses in the results below are just physical saturation (which
includes NO), nonempty allowances, and equality of the row and group orders.
No game, feasibility or shadow hypothesis is used. The order is at least two
automatically once there are two nonsingleton rows.
-/
namespace Primrose.Bounds
open Finset Ten

variable {I V : Type} [Fintype I] {S : I → Finset V} {t : ℕ}

/-- With t nonsingletons this is the real number s = 1 + e/t. -/
noncomputable def meanSize (S : I → Finset V) (t : ℕ) : ℝ :=
  1 + (excess S : ℝ) / t

theorem mean_identity (hne : ∀ i, (S i).Nonempty)
    (hc : (special S univ).card = t) (ht : 2 ≤ t) :
    ∑ j ∈ special S univ, ((S j).card : ℝ) = t * meanSize S t := by
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  rw [← Nat.cast_sum, sum_special hne, hc, Nat.cast_add, meanSize, mul_add,
    mul_one, mul_div_cancel₀ _ ht']

variable [DecidableEq I] [AddCommGroup V] [Fintype V] {a : I → V}

/-- A row's physical repair condition, with the singleton factors removed. -/
theorem row_bound_special (side : Fintype.card I = Fintype.card V)
    (hne : ∀ j, (S j).Nonempty) (hs : physicalSaturated a S) (i : I) :
    Fintype.card V ≤ (S i).card + ∏ j ∈ (special S univ).erase i, (S j).card := by
  have h := row_bound ((Displacement.actual_saturation side).mp hs) (mem_univ i)
  rwa [← prod_special hne, special_erase] at h

/-- Section 7, displayed chain. The witness i is maximal over *all* rows.
The other mean is (t s - u)/(t - 1), with u the size of this specific row. -/
theorem largest_row_bounds (side : Fintype.card I = Fintype.card V)
    (hne : ∀ j, (S j).Nonempty) (hs : physicalSaturated a S)
    (hc : (special S univ).card = t) (ht : 2 ≤ t) :
    let s := meanSize S t
    ∃ i ∈ special S univ, (∀ j, (S j).card ≤ (S i).card) ∧
      let u : ℝ := (S i).card
      s ≤ u ∧ 2 ≤ otherMean t s u ∧
      (Fintype.card V : ℝ) ≤ u + (otherMean t s u) ^ (t - 1) ∧
      u + (otherMean t s u) ^ (t - 1) ≤ s + s ^ (t - 1) := by
  have hT : (special S univ).Nonempty := card_pos.mp (by omega)
  obtain ⟨i, hi, hmax⟩ := exists_max_image _ (fun j => (S j).card) hT
  have hall : ∀ j, (S j).card ≤ (S i).card := by
    intro j
    by_cases hj : 1 < (S j).card
    · exact hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩)
    · have hbig : 1 < (S i).card := (mem_filter.mp hi).2
      omega
  have hmin : ∀ j ∈ special S univ, (2 : ℝ) ≤ (S j).card := by
    intro j hj
    exact_mod_cast (show 2 ≤ (S j).card from (mem_filter.mp hj).2)
  have hmax' : ∀ j ∈ special S univ, ((S j).card : ℝ) ≤ (S i).card :=
    fun j _ => Nat.cast_le.mpr (hall j)
  obtain ⟨hsu, hrest, ham⟩ := erase_amgm (f := fun j => ((S j).card : ℝ))
    ht hc hi hmin hmax' (mean_identity hne hc ht)
  refine ⟨i, hi, hall, hsu, hrest, ?_, endpoints ht hsu hrest⟩
  have h := row_bound_special side hne hs i
  have h' : (Fintype.card V : ℝ) ≤ (S i).card +
      ∏ j ∈ (special S univ).erase i, ((S j).card : ℝ) := by exact_mod_cast h
  exact h'.trans (add_le_add le_rfl ham)

/-- Section 7 bound in terms of e and t alone. -/
theorem mean_bound (side : Fintype.card I = Fintype.card V)
    (hne : ∀ j, (S j).Nonempty) (hs : physicalSaturated a S)
    (hc : (special S univ).card = t) (ht : 2 ≤ t) :
    (Fintype.card V : ℝ) ≤ meanSize S t + (meanSize S t) ^ (t - 1) := by
  obtain ⟨_, _, _, _, _, h, h'⟩ := largest_row_bounds side hne hs hc ht
  exact h.trans h'

/-- The precise three-row corollary in allowance units. -/
theorem three_excess (side : Fintype.card I = Fintype.card V)
    (hne : ∀ j, (S j).Nonempty) (hs : physicalSaturated a S)
    (hc : (special S univ).card = 3) :
    (3 * Real.sqrt (1 + 4 * Fintype.card V) - 9) / 2 ≤ (excess S : ℝ) := by
  have h := mean_bound side hne hs hc (by decide)
  norm_num [meanSize] at h
  have hr : Real.sqrt (1 + 4 * Fintype.card V) ≤ 3 + 2 * (excess S : ℝ) / 3 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (excess S)], by linarith only [h]⟩
  linarith only [hr]

/-- The exact bound and a uniform m^(3/2) lower bound on the number of
physical edges above m². Both are pointwise statements. -/
theorem three_physical [DecidableEq V] (side : Fintype.card I = Fintype.card V)
    (hne : ∀ j, (S j).Nonempty) (hs : physicalSaturated a S)
    (hc : (special S univ).card = 3) :
    let m := Fintype.card V
    let extra : ℝ := ((edges a S).card - m ^ 2 : ℕ)
    (m : ℝ) * ((3 * Real.sqrt (1 + 4 * m) - 9) / 2) ≤ extra ∧
      (m : ℝ) ^ (3 / 2 : ℝ) ≤ extra := by
  dsimp only
  rw [edge_count side a hne, Nat.add_sub_cancel_left, Nat.cast_mul]
  have hm : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨mul_le_mul_of_nonneg_left (three_excess side hne hs hc) hm.le, ?_⟩
  have hmin : ∑ _ ∈ special S univ, 2 ≤ ∑ i ∈ special S univ, (S i).card :=
    sum_le_sum fun _ hi => (mem_filter.mp hi).2
  rw [sum_const, smul_eq_mul, sum_special hne, hc] at hmin
  have he : 3 ≤ (excess S : ℝ) := by exact_mod_cast (by omega : 3 ≤ excess S)
  have h := mean_bound side hne hs hc (by decide)
  norm_num [meanSize] at h
  have hr : Real.sqrt (Fintype.card V) ≤ (excess S : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    have h₀ : 0 ≤ (excess S : ℝ) := Nat.cast_nonneg _
    exact ⟨h₀, by linarith only [h, he, mul_le_mul_of_nonneg_right he h₀]⟩
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hm,
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left hr hm.le

/-- The discrete ceiling logarithm agrees with the literal real expression
in the range of the paper, including m = 2. -/
theorem clog_eq_ceiling {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 (m - 1) = ⌈Real.log ((m : ℝ) - 1) / Real.log 2⌉₊ := by
  have hm' : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < m from hm))
  have h : ∀ n : ℕ, ⌈Real.log ((m : ℝ) - 1) / Real.log 2⌉₊ ≤ n ↔
      Nat.clog 2 (m - 1) ≤ n := by
    intro n
    rw [Nat.ceil_le, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)),
      ← Real.log_pow, Real.log_le_log_iff hm' (pow_pos (by norm_num) n),
      Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    have he : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [← he]
    exact_mod_cast Iff.rfl
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

/-- The two unconditional product inequalities and physical lower bound
in manuscript notation for a named side m ≥ 2. -/
theorem universal_bounds [DecidableEq V] {m : ℕ} (rows : Fintype.card I = m)
    (groupSize : Fintype.card V = m) (hm : 2 ≤ m) (hne : ∀ j, (S j).Nonempty)
    (hs : physicalSaturated a S) :
    m - 1 ≤ ∏ i, (S i).card ∧ (∏ i, (S i).card) ≤ 2 ^ excess S ∧
      m ^ 2 + m * ⌈Real.log ((m : ℝ) - 1) / Real.log 2⌉₊ ≤ (edges a S).card := by
  have side := rows.trans groupSize.symm
  obtain ⟨h₁, h₂⟩ := product_bounds side hne hs
  have h₃ := physical_clog_bound side hne hs
  rw [groupSize] at h₁ h₃
  rw [clog_eq_ceiling hm] at h₃
  exact ⟨h₁, h₂, h₃⟩

end Primrose.Bounds
