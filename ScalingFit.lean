module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 11, v10. Discrete choice and edge estimates

The two square ceilings are least natural solutions of inequalities scaled
by a positive integer. This avoids any rounding of a real square root.
The count estimates apply to any natural number of edges below the stated
caps. They make no assumptions about how the edges are constructed.
-/

namespace Primrose.Scaling

/-- Starting from the side assumption alone, the floor in the paper
gives precisely the bounds used by the two integer branches. -/
theorem floorFifth {M : ℕ} (hM : 243 ≤ M) :
    let a := ⌊(M : ℝ)^(1 / 5 : ℝ)⌋₊
    3 ≤ a ∧ a^5 ≤ M ∧ M < (a + 1)^5 := by
  let x := (M : ℝ)^(1 / 5 : ℝ)
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have hx5 : x^5 = (M : ℝ) := by
    simpa only [x, one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) M) (by decide : 5 ≠ 0)
  have hlo := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hx) 5
  have hhi := pow_lt_pow_left₀ (Nat.lt_floor_add_one x) hx (by decide : 5 ≠ 0)
  rw [hx5] at hlo hhi
  have hu : M < (⌊x⌋₊ + 1)^5 := by exact_mod_cast hhi
  have ha : 3 ≤ ⌊x⌋₊ := by
    by_contra! h
    have h3 : (⌊x⌋₊ + 1)^5 ≤ 243 :=
      Nat.pow_le_pow_left (show ⌊x⌋₊ + 1 ≤ 3 by omega) 5
    omega
  exact ⟨ha, by exact_mod_cast hlo, hu⟩

section Large

private theorem squareStep (a n : ℕ) (hn : 0 < n) :
    a * n^2 = a * (n - 1)^2 + a * (2 * n - 1) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.add_sub_cancel, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    ring

/-- The least scaled square above a threshold, with its upper bound. -/
private theorem leastScaledSquare {a C N U : ℕ} (h : N ≤ C + a * U^2) :
    ∃ v : ℕ, v ≤ U ∧ N ≤ C + a * v^2 ∧ (∀ t < v, C + a * t^2 < N) := by
  have ex : ∃ n : ℕ, N ≤ C + a * n^2 := ⟨U, h⟩
  exact ⟨Nat.find ex, Nat.find_min' ex h, Nat.find_spec ex,
    fun _ ht => Nat.lt_of_not_ge (Nat.find_min ex ht)⟩

private theorem upperFifth {a : ℕ} (ha : 6 ≤ a) :
    (a + 1)^5 ≤ a * (2 * a^2)^2 := by
  have h := Nat.pow_le_pow_left (show 6 * (a + 1) ≤ 7 * a by omega) 5
  linarith only [h, Nat.zero_le (a^5)]

private theorem sixMul {a : ℕ} (ha : 6 ≤ a) : 6 * a ≤ a^2 := by
  rw [pow_two]
  exact Nat.mul_le_mul_right a ha

private theorem symmetricProduct (a v z : ℕ) (hz : z ≤ v) :
    a * (v - z) * (v + z) + a * z^2 = a * v^2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hz
  rw [Nat.add_sub_cancel_left]
  ring

/-- The preceding square controls positive indices. A zero second
index forces zero padding. -/
theorem paddingStep {M a v z p : ℕ} (hzv : z ≤ v) (hv : M ≤ a * v^2)
    (hzmin : ∀ t < z, M + a * t^2 < a * v^2)
    (hM : M = a * (v - z) * (v + z) + p) :
    (z = 0 ∧ p = 0) ∨ (0 < z ∧ p < a * (2 * z - 1)) := by
  have heq := symmetricProduct a v z hzv
  by_cases h : z = 0
  · have hzero : a * z^2 = 0 := by simp [h]
    exact Or.inl ⟨h, by omega⟩
  · have hz : 0 < z := by omega
    have hp := hzmin (z - 1) (by omega)
    have hs := squareStep a z hz
    exact Or.inr ⟨hz, by omega⟩

/-- Least choices for both ceilings in the almost-square argument.
In fact the second index is at most 2a and the padding is below 4a². -/
theorem almostSquare {M a : ℕ} (ha : 6 ≤ a) (hlo : a^5 ≤ M) (hhi : M < (a + 1)^5) :
    ∃ v z p : ℕ, a^2 ≤ v ∧ v ≤ 2 * a^2 ∧ z ≤ 2 * a ∧
      M ≤ a * v^2 ∧ (∀ t < v, a * t^2 < M) ∧
      a * v^2 ≤ M + a * z^2 ∧ (∀ t < z, M + a * t^2 < a * v^2) ∧
      a ≤ v - z ∧ a ≤ v + z ∧ M = a * (v - z) * (v + z) + p ∧ p < 4 * a^2 := by
  have ha0 : 0 < a := by omega
  have hu : M ≤ 0 + a * (2 * a^2)^2 := by
    rw [zero_add]
    exact hhi.le.trans (upperFifth ha)
  obtain ⟨v, hvu, hv, hvmin⟩ := leastScaledSquare hu
  simp only [zero_add] at hv hvmin
  have hvl : a^2 ≤ v := by
    apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
    apply Nat.le_of_mul_le_mul_left _ ha0
    calc
      a * (a^2)^2 = a^5 := by ring
      _ ≤ M := hlo
      _ ≤ a * v^2 := hv
  have ha2 := sixMul ha
  have hzu : a * v^2 ≤ M + a * (2 * a)^2 := by
    have hd : 2 * v - 1 ≤ (2 * a)^2 := by
      rw [mul_pow]
      omega
    rw [squareStep a v (by omega)]
    exact Nat.add_le_add (hvmin (v - 1) (by omega)).le (Nat.mul_le_mul_left a hd)
  obtain ⟨z, hz2, hz, hzmin⟩ := leastScaledSquare hzu
  have hzv : z ≤ v := by omega
  have heq := symmetricProduct a v z hzv
  let m := a * (v - z) * (v + z)
  have hm : m ≤ M := by
    unfold m
    omega
  have hM : M = m + (M - m) := (Nat.add_sub_of_le hm).symm
  refine ⟨v, z, M - m, hvl, hvu, hz2, hv, hvmin, hz, hzmin, by omega, by omega, hM, ?_⟩
  rcases paddingStep hzv hv hzmin hM with ⟨_, hp⟩ | ⟨_, hp⟩
  · omega
  · calc
      M - m < a * (2 * z - 1) := hp
      _ ≤ a * (4 * a) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * a^2 := by ring

private theorem fifthLower {a : ℕ} (ha : 6 ≤ a) : 216 * a^2 ≤ a^5 := by
  calc
    216 * a^2 = 6^3 * a^2 := rfl
    _ ≤ a^3 * a^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha 3)
    _ = a^5 := by ring

/-- Two strict size estimates used after choosing the factors. -/
theorem largeSizes {a : ℕ} (ha : 6 ≤ a) :
    a^5 - a > 20 * (6 * a^2 + a + 1) ∧
    a^5 - 6 * a^2 > 4 * (a + 1) + 2 * (6 * a^2) + 3 * a + 1 := by
  have hbig := fifthLower ha
  have ha2 := sixMul ha
  constructor <;> omega

/-- The product estimate with an arbitrary displacement excess e.
The two hypotheses on p and e are exactly the scaled bounds in v10. -/
theorem largeProduct {M a p e : ℕ} (ha : 6 ≤ a) (hlo : a^5 ≤ M)
    (hp : 2 * p < 12 * a^2) (he : 2 * e ≤ 25 * a^2) :
    (M + 2 * p) * (M + e) ≤ M^2 + 26 * M * a^2 := by
  have hbig : 100 * a^2 ≤ M := by
    have h := fifthLower ha
    omega
  have hm := Nat.mul_le_mul_right (a^2) hbig
  have hsum := Nat.mul_le_mul_left M (show 2 * (2 * p + e) ≤ 49 * a^2 by omega)
  have hcross := Nat.mul_le_mul hp.le he
  linarith only [hm, hsum, hcross]

/-- Large-side interface for Theorem 11. The factors and padding come
from the least scaled squares in `almostSquare`. -/
theorem large {M a : ℕ} (ha : 6 ≤ a) (hlo : a^5 ≤ M) (hhi : M < (a + 1)^5) :
    ∃ b c p : ℕ, M = a * b * c + p ∧ a ≤ b ∧ a ≤ c ∧ p < 6 * a^2 ∧
      (M + 2 * p) * (M + (3 * (a + b + c) - 12)) ≤ M^2 + 26 * M * a^2 ∧
      a^5 - a > 20 * (6 * a^2 + a + 1) ∧
      a^5 - 6 * a^2 > 4 * (a + 1) + 2 * (6 * a^2) + 3 * a + 1 := by
  obtain ⟨v, z, p, hvl, hvu, hz, _, _, _, _, hb, hc, hM, hp⟩ :=
    almostSquare ha hlo hhi
  have ha2 := sixMul ha
  refine ⟨v - z, v + z, p, hM, hb, hc, by omega, ?_, largeSizes ha⟩
  exact largeProduct ha hlo (by omega) (by omega)

end Large

section Small

/-- A prime from the manuscript's list avoiding the side length. -/
theorem smallPrime {M : ℕ} (hpos : 0 < M) (hhi : M < 7776) :
    ∃ A ∈ ({23, 29, 31} : Finset ℕ), Nat.Coprime A M := by
  by_cases h23 : 23 ∣ M
  · by_cases h29 : 29 ∣ M
    · have h31 : ¬31 ∣ M := by
        intro hd
        have hpair := (show Nat.Coprime 23 29 by decide).mul_dvd_of_dvd_of_dvd h23 h29
        have hall := (show Nat.Coprime (23 * 29) 31 by decide).mul_dvd_of_dvd_of_dvd hpair hd
        have hprod := Nat.le_of_dvd hpos hall
        omega
      exact ⟨31, by decide, (show Nat.Prime 31 by decide).coprime_iff_not_dvd.mpr h31⟩
    exact ⟨29, by decide, (show Nat.Prime 29 by decide).coprime_iff_not_dvd.mpr h29⟩
  exact ⟨23, by decide, (show Nat.Prime 23 by decide).coprime_iff_not_dvd.mpr h23⟩

/-- Integer substitute for the concavity estimate. In each interval
compare the upper bound on e to the lower bound on M. -/
theorem smallFifth {M e : ℕ} (hlo : 243 ≤ M) (hhi : M < 7776)
    (he : 23 * e ≤ 23 * 86 + 2 * M) :
    e^5 ≤ 26^5 * M^2 := by
  have box (L U : ℕ) (hl : L ≤ M) (hu : e ≤ U) (h : U^5 ≤ 26^5 * L^2) :
      e^5 ≤ 26^5 * M^2 :=
    (Nat.pow_le_pow_left hu 5).trans
      (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)))
  by_cases h1 : M < 1700
  · exact box 243 234 hlo (by omega) (by decide)
  by_cases h2 : M < 4800
  · exact box 1700 504 (by omega) (by omega) (by decide)
  exact box 4800 762 (by omega) (by omega) (by decide)

/-- Small-side interface. B and s are the actual Euclidean quotient
and remainder, and the excess estimate is an exact integer inequality. -/
theorem small {M a : ℕ} (ha : 3 ≤ a) (ha' : a < 6)
    (hlo : a^5 ≤ M) (hhi : M < (a + 1)^5) :
    ∃ A B s : ℕ, A ∈ ({23, 29, 31} : Finset ℕ) ∧ Nat.Coprime A M ∧
      B = M / A ∧ s = M % A ∧ M = A * B + s ∧ 7 ≤ B ∧ s < A ∧
      (2 * A + 2 * B + s - 6)^5 ≤ 26^5 * M^2 := by
  have hm : 243 ≤ M := (Nat.pow_le_pow_left ha 5).trans hlo
  have hM : M < 7776 := hhi.trans_le (Nat.pow_le_pow_left (show a + 1 ≤ 6 by omega) 5)
  obtain ⟨A, hA, hcp⟩ := smallPrime (by omega) hM
  have hbounds : 23 ≤ A ∧ A ≤ 31 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    omega
  have hpos : 0 < A := by omega
  have hB : 7 ≤ M / A := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  have hs := Nat.mod_lt M hpos
  have hdiv : 23 * (M / A) ≤ M :=
    (Nat.mul_le_mul_right _ hbounds.1).trans (Nat.mul_div_le M A)
  refine ⟨A, M / A, M % A, hA, hcp, rfl, rfl, (Nat.div_add_mod M A).symm, hB, hs, ?_⟩
  exact smallFifth hm hM (by omega)

/-- The scalar depth requirements of the small case in line 845. -/
theorem smallDepth {M a A k : ℕ} (ha : 3 ≤ a) (ha' : a < 6) (hlo : a^5 ≤ M)
    (hA : A ∈ ({23, 29, 31} : Finset ℕ)) (hk : k ≤ a - 1) :
    k ≤ 4 ∧ k - 1 ≤ A - 2 ∧ 4 * (k + 1) ≤ M := by
  have hm : 243 ≤ M := (Nat.pow_le_pow_left ha 5).trans hlo
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA
  exact ⟨by omega, by omega, by omega⟩

/-- The cyclic parameters and edge arithmetic at M = 243 in lines 856 to 857. -/
theorem smallBoundary :
    Nat.Coprime 23 243 ∧ 243 / 23 = 10 ∧ 243 % 23 = 13 ∧
    243 * (243 + (2 * 23 + 2 * 10 + 13 - 6)) = 76788 := by decide

end Small

section Counts

/-- The weighted pair count of lines 944 to 946 for a permutation of
the labels. For displacement h use `shift := Equiv.addRight h`, so that
the mapped set in the intersection is V shifted by minus h. -/
theorem pairCount {G : Type*} [Fintype G] [DecidableEq G] {M p : ℕ}
    {U V : Finset G} (hM : M = Fintype.card G + p)
    (hU : U.card = p) (hV : V.card = p) (shift : G ≃ G) :
    let N : ℕ := ∑ y : G, (1 + if y ∈ U then 1 else 0) * (1 + if shift y ∈ V then 1 else 0)
    N = M + p + (U ∩ V.map shift.symm.toEmbedding).card ∧ N ≤ M + 2 * p := by
  let W := V.map shift.symm.toEmbedding
  have hW : W.card = p := (Finset.card_map _).trans hV
  have expand (y : G) :
      ((1 + if y ∈ U then 1 else 0) * (1 + if shift y ∈ V then 1 else 0) : ℕ) =
        1 + (if y ∈ U then 1 else 0) + (if y ∈ W then 1 else 0) +
        (if y ∈ U ∩ W then 1 else 0) := by
    by_cases hu : y ∈ U <;> by_cases hv : shift y ∈ V <;>
      simp [W, Finset.mem_map_equiv, hu, hv]
  have hi : (U ∩ W).card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
  simp only [expand, Finset.sum_add_distrib, Finset.sum_ite_mem_eq, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]
  constructor
  · rw [hU, hW, hM]
  · omega

/-- Raise the large-side excess per row to the fifth power. -/
theorem largeExcessFifth {M a : ℕ} (hlo : a^5 ≤ M) :
    (26 * a^2)^5 ≤ 26^5 * M^2 := by
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  calc
    (a^2)^5 = (a^5)^2 := by ring
    _ ≤ M^2 := Nat.pow_le_pow_left hlo 2

/-- Integer count bound from the small-side product, also valid for
any per-row excess satisfying the same fifth-power bound. -/
theorem smallEdgeFifth {M E e : ℕ} (hE : E ≤ M * (M + e)) (he : e^5 ≤ 26^5 * M^2) :
    (E - M^2)^5 ≤ 26^5 * M^7 := by
  have h : E - M^2 ≤ M * e := by
    apply Nat.sub_le_iff_le_add'.mpr
    exact hE.trans_eq (by ring)
  calc
    (E - M^2)^5 ≤ (M * e)^5 := Nat.pow_le_pow_left h 5
    _ = M^5 * e^5 := mul_pow _ _ _
    _ ≤ M^5 * (26^5 * M^2) := Nat.mul_le_mul_left _ he
    _ = 26^5 * M^7 := by ring

/-- Integer count bound from the large-side estimate in `large`. -/
theorem largeEdgeFifth {M E a : ℕ} (hlo : a^5 ≤ M) (hE : E ≤ M^2 + 26 * M * a^2) :
    (E - M^2)^5 ≤ 26^5 * M^7 := by
  exact smallEdgeFifth (hE.trans_eq (by ring)) (largeExcessFifth hlo)

/-- Exact comparison via a fifth power. The exponent on the right
is real, so the division by 5 is not Euclidean division. -/
theorem fifth_iff_rpow (x M n : ℕ) :
    x^5 ≤ 26^5 * M^n ↔ (x : ℝ) ≤ 26 * (M : ℝ)^((n : ℝ) / 5) := by
  have h5 : ((M : ℝ)^((n : ℝ) / 5))^5 = (M : ℝ)^n := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg M),
      show (n : ℝ) / 5 * ↑(5 : ℕ) = n by norm_num, Real.rpow_natCast]
  calc
    x^5 ≤ 26^5 * M^n ↔ (x : ℝ)^5 ≤ (26 : ℝ)^5 * (M : ℝ)^n := by norm_cast
    _ ↔ (x : ℝ)^5 ≤ (26 * (M : ℝ)^((n : ℝ) / 5))^5 := by rw [mul_pow, h5]
    _ ↔ _ := pow_le_pow_iff_left₀ (Nat.cast_nonneg x) (by positivity) (by decide)

/-- Per-row form of the constant 26, for either choice of excess. -/
theorem excessFifth_iff_real (e M : ℕ) :
    e^5 ≤ 26^5 * M^2 ↔ (e : ℝ) ≤ 26 * (M : ℝ)^(2 / 5 : ℝ) := by
  simpa only [Nat.cast_ofNat] using fifth_iff_rpow e M 2

/-- Exact natural-number form of the edge bound in Theorem 11.
Truncated subtraction also gives the right answer when E is below M². -/
theorem edgeFifth_iff_real (E M : ℕ) :
    (E - M^2)^5 ≤ 26^5 * M^7 ↔
      (E : ℝ) ≤ (M : ℝ)^2 + 26 * (M : ℝ)^(7 / 5 : ℝ) := by
  rw [fifth_iff_rpow, Nat.cast_ofNat]
  by_cases h : M^2 ≤ E
  · rw [Nat.cast_sub h, Nat.cast_pow]
    exact sub_le_iff_le_add'
  · have hle : E ≤ M^2 := le_of_not_ge h
    have hle' : (E : ℝ) ≤ (M : ℝ)^2 := by exact_mod_cast hle
    have hpos : 0 ≤ 26 * (M : ℝ)^(7 / 5 : ℝ) := by positivity
    rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]
    exact iff_of_true hpos (hle'.trans (le_add_of_nonneg_right hpos))

/-- Final real bound for a count controlled by the small-side product. -/
theorem smallEdgeReal {M E e : ℕ} (hE : E ≤ M * (M + e)) (he : e^5 ≤ 26^5 * M^2) :
    (E : ℝ) ≤ (M : ℝ)^2 + 26 * (M : ℝ)^(7 / 5 : ℝ) :=
  (edgeFifth_iff_real E M).mp (smallEdgeFifth hE he)

/-- Final real bound for a count controlled by the large-side estimate. -/
theorem largeEdgeReal {M E a : ℕ} (hlo : a^5 ≤ M) (hE : E ≤ M^2 + 26 * M * a^2) :
    (E : ℝ) ≤ (M : ℝ)^2 + 26 * (M : ℝ)^(7 / 5 : ℝ) :=
  (edgeFifth_iff_real E M).mp (largeEdgeFifth hlo hE)

end Counts

end Primrose.Scaling
