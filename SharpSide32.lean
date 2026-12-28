module

public import Fractional

@[expose] public section

/-! small-binary.tex, additional weight bound at side 32.
Use the rational operator from the previous formalization. There are no
compatibility conditions on the three sets of holes. -/
namespace Primrose.Sharp.Side32
open Finset Balance

variable {I V : Type} {X : Finset I} {Y Z : Finset V}

/-- The common unnormalized row margin. -/
def scale (Y Z : Finset V) (p : vec I V) : ℚ :=
  1 + (∑ j ∈ Y, p (col j)) + ∑ k ∈ Z, p (symb k)

variable [AddCommGroup V] [DecidableEq V] {a : I → V}

/-- This table is only evaluated on the surviving box for the margin equations. -/
def normalized (a : I → V) (Y Z : Finset V) (p : vec I V) : Table I V :=
  (scale Y Z p)⁻¹ • neutral a p

theorem edge_value {p : vec I V} {i : I} {j k : V} (he : k = a i + j) :
    normalized a Y Z p i j k =
    (p (row i) + p (col j) + p (symb k)) / scale Y Z p := by
  simp only [normalized, neutral, Pi.smul_apply, smul_eq_mul, ite_eq_left he, div_eq_mul_inv]
  exact mul_comm _ _

theorem off_edge {p : vec I V} {i : I} {j k : V} (hne : k ≠ a i + j) :
    normalized a Y Z p i j k = 0 := by
  simp [normalized, neutral, hne]

variable [DecidableEq I] {p : vec I V}

/-- The three constant margins initially have potentially different formulas.
Equal cardinalities and Balance.common identify them before dividing. -/
theorem common_margin (hx : X.card = 29) (hy : Y.card = 29) (hz : Z.card = 29)
    (sol : operator a X Y Z 29 p = fun _ => 1) :
    (∀ i ∈ X, margin X Y Z (neutral a p) (row i) = scale Y Z p) ∧
    (∀ j ∈ Y, margin X Y Z (neutral a p) (col j) = scale Y Z p) ∧
    (∀ k ∈ Z, margin X Y Z (neutral a p) (symb k) = scale Y Z p) := by
  let v := 1 + (∑ i ∈ X, p (row i)) + ∑ k ∈ Z, p (symb k)
  let t := 1 + (∑ i ∈ X, p (row i)) + ∑ j ∈ Y, p (col j)
  have hr (i) (hi : i ∈ X) : margin X Y Z (neutral a p) (row i) = scale Y Z p := by
    have h : act a X Y Z 29 p (row i) = 1 := congrFun sol (row i)
    simp only [row, act, ite_eq_left hi] at h
    unfold scale row
    linarith only [h]
  have hc (j) (hj : j ∈ Y) : margin X Y Z (neutral a p) (col j) = v := by
    have h : act a X Y Z 29 p (col j) = 1 := congrFun sol (col j)
    simp only [col, act, ite_eq_left hj] at h
    unfold v col
    linarith only [h]
  have hs (k) (hk : k ∈ Z) : margin X Y Z (neutral a p) (symb k) = t := by
    have h : act a X Y Z 29 p (symb k) = 1 := congrFun sol (symb k)
    simp only [symb, act, ite_eq_left hk] at h
    unfold t symb
    linarith only [h]
  obtain ⟨ev, et⟩ := Balance.common hx hy hz (by decide) (neutral a p) (scale Y Z p) v t hr hc hs
  exact ⟨hr, fun j hj => (hc j hj).trans ev.symm, fun k hk => (hs k hk).trans et.symm⟩

variable [Fintype I] [Fintype V]

/-- Dividing by the positive maximum M puts the potential inside the unit box.
Linearity then gives -M ≤ 29p - 1 ≤ 12M on every coordinate. -/
theorem potential_bounds (hx : X.card = 29) (est : Estimates a X Y Z 29 3)
    (sol : operator a X Y Z 29 p = fun _ => 1) :
    ∀ u, 16 / (17 * 29) ≤ p u ∧ p u ≤ 1 / 17 := by
  obtain ⟨h₀, hrow⟩ := positive_row est (by decide) sol
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < X.card by omega)
  have : Nonempty (Nodes I V) := ⟨row i⟩
  obtain ⟨v, _, hv⟩ := exists_max_image univ p univ_nonempty
  let M := p v
  have hm : 0 < M := (hrow i hi).trans_le (hv _ (mem_univ _))
  have box (u : Nodes I V) : -(0 : ℚ) ≤ (M⁻¹ • p) u ∧ (M⁻¹ • p) u ≤ 1 + 0 := by
    simp only [neg_zero, add_zero, Pi.smul_apply, smul_eq_mul]
    have hinv := (inv_pos.mpr hm).le
    exact ⟨mul_nonneg hinv (h₀ u),
      (mul_le_mul_of_nonneg_left (hv u (mem_univ _)) hinv).trans_eq (inv_mul_cancel₀ hm.ne')⟩
  have interval (u) : -M ≤ 29 * p u - 1 ∧ 29 * p u - 1 ≤ 12 * M := by
    have h := error_box est (M⁻¹ • p) 0 le_rfl box u
    rw [map_smul, sol] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    norm_num only [mul_one, mul_zero, sub_zero, add_zero] at h
    rw [show 29 * (M⁻¹ * p u) - M⁻¹ = (29 * p u - 1) / M by rw [div_eq_mul_inv]; ring,
        le_div_iff₀ hm, div_le_iff₀ hm] at h
    simpa only [neg_mul, one_mul] using h
  have top : M ≤ 1 / 17 := by
    have h : 29 * M - 1 ≤ 12 * M := (interval v).2
    linarith only [h]
  intro u
  exact ⟨by linarith only [top, (interval u).1], (hv u (mem_univ _)).trans top⟩

/-- A certificate includes the equation, the range of the unscaled potential,
the normalization bound, and the three margin checks on the very same table. -/
structure Certificate (a : I → V) (X : Finset I) (Y Z : Finset V) (p : vec I V) : Prop where
  equation : operator a X Y Z 29 p = fun _ => 1
  potential : ∀ u, 16 / (17 * 29) ≤ p u ∧ p u ≤ 1 / 17
  denominator : 1 ≤ scale Y Z p ∧ scale Y Z p ≤ 1 + 58 / 17
  lower : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, k = a i + j → 16 / 725 ≤ normalized a Y Z p i j k
  rows : ∀ i ∈ X, (∑ j ∈ Y, ∑ k ∈ Z, normalized a Y Z p i j k) = 1
  cols : ∀ j ∈ Y, (∑ i ∈ X, ∑ k ∈ Z, normalized a Y Z p i j k) = 1
  symbols : ∀ k ∈ Z, (∑ i ∈ X, ∑ j ∈ Y, normalized a Y Z p i j k) = 1

/-- No special choice of solution is required. -/
theorem certify (hx : X.card = 29) (hy : Y.card = 29) (hz : Z.card = 29)
    (est : Estimates a X Y Z 29 3) (sol : operator a X Y Z 29 p = fun _ => 1) :
    Certificate a X Y Z p := by
  have h := potential_bounds hx est sol
  have range (T : Finset V) (ht : T.card = 29) (f : V → Nodes I V) :
      0 ≤ (∑ v ∈ T, p (f v)) ∧ (∑ v ∈ T, p (f v)) ≤ 29 / 17 := by
    refine ⟨sum_nonneg (fun v _ => le_trans (by norm_num) (h (f v)).1), ?_⟩
    calc
      _ ≤ ∑ _ ∈ T, (1 : ℚ)/17 := sum_le_sum (fun v _ => (h (f v)).2)
      _ = _ := by rw [sum_const, ht, nsmul_eq_mul]; norm_num
  obtain ⟨loY, hiY⟩ := range Y hy col
  obtain ⟨loZ, hiZ⟩ := range Z hz symb
  have lo : 1 ≤ scale Y Z p := by unfold scale; linarith only [loY, loZ]
  have up : scale Y Z p ≤ 1 + 58 / 17 := by unfold scale; linarith only [hiY, hiZ]
  have pos : 0 < scale Y Z p := zero_lt_one.trans_le lo
  obtain ⟨hr, hc, hs⟩ := common_margin hx hy hz sol
  refine ⟨sol, h, ⟨lo, up⟩, ?_, ?_, ?_, ?_⟩
  · intro i _ j _ k _ he
    rw [edge_value he, le_div_iff₀ pos]
    linarith only [up, (h (row i)).1, (h (col j)).1, (h (symb k)).1]
  · intro i hi
    change margin X Y Z (normalized a Y Z p) (row i) = 1
    rw [normalized, margin_smul, hr i hi, inv_mul_cancel₀ pos.ne']
  · intro j hj
    change margin X Y Z (normalized a Y Z p) (col j) = 1
    rw [normalized, margin_smul, hc j hj, inv_mul_cancel₀ pos.ne']
  · intro k hk
    change margin X Y Z (normalized a Y Z p) (symb k) = 1
    rw [normalized, margin_smul, hs k hk, inv_mul_cancel₀ pos.ne']

theorem comparison : (4 : ℚ) / 319 < 16 / 725 ∧
    (3 * 16 / 17 : ℚ) / (29 * (1 + 58 / 17)) = 16 / 725 := by norm_num

omit [Fintype I] [Fintype V] in
theorem Certificate.paper (h : Certificate a X Y Z p) :
    ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, k = a i + j → 4 / 319 < normalized a Y Z p i j k :=
  fun i hi j hj k hk he => comparison.1.trans_le (h.lower i hi j hj k hk he)

omit [Fintype I] [Fintype V] in
theorem Certificate.fractional (h : Certificate a X Y Z p) :
    Primrose.fractional true a (fun _ => {0}) X Y Z := by
  refine ⟨normalized a Y Z p, ?_, h.rows, h.cols, h.symbols⟩
  intro i hi j hj k hk
  have hm : member a (fun _ => {0}) i j k ↔ k = a i + j := by
    rw [member, mem_singleton, Ten.offset, sub_eq_zero, sub_eq_iff_eq_add]
  rw [hm]
  by_cases he : k = a i + j
  · have hp : 0 < normalized a Y Z p i j k :=
      lt_of_lt_of_le (by norm_num) (h.lower i hi j hj k hk he)
    exact ⟨hp.le, fun _ => he, fun _ _ => hp⟩
  · simp [off_edge he, he]

/-- Any three independently chosen survivor sets of size 29. -/
theorem survivors (e : I ≃ V) (b : I) (ha : ∀ i, i ≠ b → a i = e i)
    (hm : Fintype.card V = 32) (hx : X.card = 29) (hy : Y.card = 29) (hz : Z.card = 29) :
    ∃ p, Certificate a X Y Z p := by
  have est : Estimates a X Y Z 29 3 := neutral_estimates e b ha hx hy hz hm (by decide)
  obtain ⟨p, sol⟩ := solve est (by decide) (fun _ => 1)
  exact ⟨p, certify hx hy hz est sol⟩

/-- In the paper's parametrization the three hole sets have no shared pin maps. -/
theorem three_holes (e : I ≃ V) (b : I) (ha : ∀ i, i ≠ b → a i = e i)
    (hm : Fintype.card V = 32) {T : Finset I} {C D : Finset V}
    (ht : T.card = 3) (hc : C.card = 3) (hd : D.card = 3) :
    ∃ p, Certificate a (univ \ T) (univ \ C) (univ \ D) p := by
  apply survivors e b ha hm
  · rw [card_univ_sdiff, Fintype.card_congr e, hm, ht]
  · rw [card_univ_sdiff, hm, hc]
  · rw [card_univ_sdiff, hm, hd]

end Primrose.Sharp.Side32

namespace Primrose.Sharp
open Finset Balance

/-- Direct table form of the side-32 bound. The single rational table witnesses
all three unit margins, the stronger lower bound and zero off the neutral support. -/
theorem side32 {I V : Type} [DecidableEq I] [Fintype I] [AddCommGroup V]
    [DecidableEq V] [Fintype V] {a : I → V}
    (e : I ≃ V) (b : I) (ha : ∀ i, i ≠ b → a i = e i) (hm : Fintype.card V = 32)
    {T : Finset I} {C D : Finset V} (ht : T.card = 3) (hc : C.card = 3) (hd : D.card = 3) :
    let X := univ \ T
    let Y := univ \ C
    let Z := univ \ D
    ∃ w : Table I V,
      (∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z,
        (k = a i + j → (4 : ℚ) / 319 < 16 / 725 ∧ 16 / 725 ≤ w i j k) ∧
        (k ≠ a i + j → w i j k = 0)) ∧
      (∀ i ∈ X, (∑ j ∈ Y, ∑ k ∈ Z, w i j k) = 1) ∧
      (∀ j ∈ Y, (∑ i ∈ X, ∑ k ∈ Z, w i j k) = 1) ∧
      (∀ k ∈ Z, (∑ i ∈ X, ∑ j ∈ Y, w i j k) = 1) := by
  obtain ⟨p, h⟩ := Side32.three_holes e b ha hm ht hc hd
  refine ⟨Side32.normalized a (univ \ C) (univ \ D) p, ?_, h.rows, h.cols, h.symbols⟩
  exact fun i hi j hj k hk =>
    ⟨fun he => ⟨Side32.comparison.1, h.lower i hi j hj k hk he⟩, Side32.off_edge⟩

end Primrose.Sharp
