module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Section 7. AM-GM and comparison of the two means

The AM-GM argument normalizes the entries by r and multiplies the elementary
inequalities fᵢ/r ≤ exp(fᵢ/r - 1). The total exponent vanishes. The final
power comparison uses just induction, including the endpoint t = 2.
-/
namespace Primrose.Bounds
open Finset

/-- Finite AM-GM in product form with the mean specified by its sum. -/
theorem amgm {I : Type} (T : Finset I) (f : I → ℝ) {r : ℝ}
    (hf : ∀ i ∈ T, 0 ≤ f i) (hr : 0 < r) (avg : ∑ i ∈ T, f i = T.card * r) :
    ∏ i ∈ T, f i ≤ r ^ T.card := by
  have total : ∑ i ∈ T, (f i / r - 1) = 0 := by
    simp only [div_eq_mul_inv]
    rw [sum_sub_distrib, ← sum_mul, avg, mul_assoc, mul_inv_cancel₀ hr.ne',
      sum_const, nsmul_eq_mul, sub_self]
  calc
    _ ≤ ∏ i ∈ T, (Real.exp (f i / r - 1) * r) := by
      refine prod_le_prod₀ hf fun i _ => (div_le_iff₀ hr).mp ?_
      simpa only [sub_add_cancel] using Real.add_one_le_exp (f i / r - 1)
    _ = _ := by rw [prod_mul_distrib, ← Real.exp_sum, total, Real.exp_zero, one_mul, prod_const]

/-- On [1,∞), the power difference dominates n times the difference of bases. -/
theorem power_gap {x y : ℝ} (hy : 1 ≤ y) (hxy : y ≤ x) (n : ℕ) :
    y ^ n + n * (x - y) ≤ x ^ n := by
  have hx := hy.trans hxy
  have hd : 0 ≤ x - y := sub_nonneg.mpr hxy
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 1 ≤ y ^ n := one_le_pow₀ hy
    have h₁ := mul_le_mul_of_nonneg_right hp hd
    have h₂ := mul_le_mul_of_nonneg_left hx (mul_nonneg (Nat.cast_nonneg n) hd)
    have h₃ := mul_le_mul_of_nonneg_right ih (zero_le_one.trans hx)
    rw [pow_succ, pow_succ, Nat.cast_succ]
    linarith only [h₁, h₂, h₃]

/-- Mean of the remaining t - 1 sizes when the removed size is x. -/
noncomputable def otherMean (t : ℕ) (s x : ℝ) : ℝ :=
  (t * s - x) / (t - 1 : ℝ)

variable {t : ℕ} {s u : ℝ}

private theorem denom_pos (ht : 2 ≤ t) : 0 < (t : ℝ) - 1 := by
  exact sub_pos.mpr (by exact_mod_cast (show 1 < t from ht))

theorem otherMean_self (ht : 2 ≤ t) (s : ℝ) : otherMean t s s = s := by
  rw [otherMean, div_eq_iff (denom_pos ht).ne']
  ring

theorem otherMean_anti (ht : 2 ≤ t) (s : ℝ) : Antitone (otherMean t s) := by
  intro x y h
  exact div_le_div_of_nonneg_right (sub_le_sub_left h _) (denom_pos ht).le

/-- Both facts about the interval in the last step of the manuscript. -/
theorem interval_comparison (ht : 2 ≤ t) (hu : 2 ≤ otherMean t s u) :
    (∀ x ∈ Set.Icc s u, 2 ≤ otherMean t s x) ∧
    AntitoneOn (fun x => x + (otherMean t s x) ^ (t - 1)) (Set.Icc s u) := by
  have lo : ∀ x ∈ Set.Icc s u, 2 ≤ otherMean t s x :=
    fun _ hx => hu.trans (otherMean_anti ht s hx.2)
  refine ⟨lo, ?_⟩
  intro x _ y hy hxy
  have hp := power_gap ((show (1 : ℝ) ≤ 2 by norm_num).trans (lo y hy))
    (otherMean_anti ht s hxy) (t - 1)
  have hdiff : ((t - 1 : ℕ) : ℝ) * (otherMean t s x - otherMean t s y) = y - x := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one, otherMean, otherMean,
      ← sub_div, mul_div_cancel₀ _ (denom_pos ht).ne']
    ring
  rw [hdiff] at hp
  dsimp only
  linarith only [hp]

theorem endpoints (ht : 2 ≤ t) (hsu : s ≤ u) (hu : 2 ≤ otherMean t s u) :
    u + (otherMean t s u) ^ (t - 1) ≤ s + s ^ (t - 1) := by
  have h := (interval_comparison ht hu).2
    (Set.left_mem_Icc.mpr hsu) (Set.right_mem_Icc.mpr hsu) hsu
  simpa only [otherMean_self ht] using h

/-- A largest entry dominates the mean. On deleting it, the remaining
mean is at least two, and controls the product of the remaining entries. -/
theorem erase_amgm {I : Type} [DecidableEq I] {T : Finset I} {i : I} {f : I → ℝ}
    (ht : 2 ≤ t) (hc : T.card = t) (hi : i ∈ T) (hmin : ∀ j ∈ T, 2 ≤ f j)
    (hmax : ∀ j ∈ T, f j ≤ f i) (avg : ∑ j ∈ T, f j = t * s) :
    s ≤ f i ∧ 2 ≤ otherMean t s (f i) ∧
      ∏ j ∈ T.erase i, f j ≤ (otherMean t s (f i)) ^ (t - 1) := by
  have hpos : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have he : (T.erase i).card = t - 1 := by rw [card_erase_of_mem hi, hc]
  have hc' : ((T.erase i).card : ℝ) = (t : ℝ) - 1 := by
    rw [he, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  have rest : ∑ j ∈ T.erase i, f j = (T.erase i).card * otherMean t s (f i) := by
    rw [hc', otherMean, mul_div_cancel₀ _ (denom_pos ht).ne', ← avg, eq_sub_iff_add_eq]
    exact sum_erase_add T f hi
  have hrest : 2 ≤ otherMean t s (f i) := by
    have h : ∑ _ ∈ T.erase i, (2 : ℝ) ≤ ∑ j ∈ T.erase i, f j :=
      sum_le_sum fun j hj => hmin j (mem_of_mem_erase hj)
    rw [sum_const, nsmul_eq_mul, rest, hc'] at h
    exact (mul_le_mul_iff_right₀ (denom_pos ht)).mp h
  refine ⟨?_, hrest, ?_⟩
  · have h : ∑ j ∈ T, f j ≤ ∑ _ ∈ T, f i := sum_le_sum hmax
    rw [avg, sum_const, nsmul_eq_mul, hc] at h
    exact (mul_le_mul_iff_right₀ hpos).mp h
  · have nonneg : ∀ j ∈ T.erase i, 0 ≤ f j :=
      fun j hj => (show (0 : ℝ) ≤ 2 by norm_num).trans (hmin j (mem_of_mem_erase hj))
    have h := amgm _ _ nonneg (lt_of_lt_of_le (by norm_num) hrest) rest
    rwa [he] at h

end Primrose.Bounds
