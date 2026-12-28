module

public import LatinMargins
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Page 3. Strictly positive rational weights on a Latin extension

The extension can be any superset. The original Latin edges compensate for
the loads of the newly added triples. All weights in a certificate are
chosen at once.
-/
namespace Primrose.Bounds.Latin
open Finset Classical

variable {I : Type} [Fintype I] {L H : I → I → I → Prop}

private theorem fractional_of_margins {w : I → I → I → ℚ}
    (hm : margins w 1) (hp : ∀ i j k, H i j k → 0 < w i j k)
    (hz : ∀ i j k, ¬H i j k → w i j k = 0) : Host.fractional true H univ univ univ := by
  refine ⟨w, ?_, fun i _ => hm.1 i, fun j _ => hm.2.1 j, fun k _ => hm.2.2 k⟩
  intro i _ j _ k _
  by_cases h : H i j k
  · exact ⟨(hp i j k h).le, fun _ => h, fun _ => hp i j k⟩
  · simp [hz i j k h, h]

variable [Nonempty I]

/-- Before extending, each of the m² original edges can be given weight 1/m. -/
theorem uniform (hL : square L) : Host.fractional true L univ univ univ := by
  have hm : (0 : ℚ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  let r : ℚ := 1 / Fintype.card I
  have hr : 0 < r := one_div_pos.mpr hm
  have htotal : (∑ _ : I, r) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hm.ne'
  refine fractional_of_margins (w := indicator L r) ?_ ?_ ?_
  · refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩
    · exact (sum_congr rfl fun j _ => unique_sum (hL.1 i j) r).trans htotal
    · exact (sum_congr rfl fun i _ => unique_sum (hL.1 i j) r).trans htotal
    · exact (sum_congr rfl fun i _ => unique_sum (hL.2.1 i k) r).trans htotal
  · intro i j k h
    simp [indicator, h, hr]
  · intro i j k h
    simp [indicator, h]

def rowLoad (W : I → I → I → ℚ) (i : I) := ∑ j, ∑ k, W i j k
def colLoad (W : I → I → I → ℚ) (j : I) := ∑ i, ∑ k, W i j k
def symLoad (W : I → I → I → ℚ) (k : I) := ∑ i, ∑ j, W i j k

omit [Nonempty I] in
/-- q is the total added mass. Each of the three load vectors has sum q. -/
theorem load_totals {W : I → I → I → ℚ} {q : ℚ}
    (ht : (∑ i, ∑ j, ∑ k, W i j k) = q) :
    (∑ i, rowLoad W i) = q ∧ (∑ j, colLoad W j) = q ∧ (∑ k, symLoad W k) = q := by
  refine ⟨ht, ?_, ?_⟩
  · unfold colLoad
    rw [sum_comm, ht]
  · unfold symLoad
    rw [sum_comm]
    exact (sum_congr rfl fun _ _ => sum_comm).trans ht

/-- W records the weights on new edges only. -/
noncomputable def reweight (L : I → I → I → Prop) (W : I → I → I → ℚ) (q : ℚ)
    (i j k : I) : ℚ :=
  linear L (fun u => 1 + 2 * q / Fintype.card I - rowLoad W u)
    (fun v => -colLoad W v) (fun w => -symLoad W w) i j k *
    (Fintype.card I : ℚ)⁻¹ + W i j k

/-- Each old plane contributes 1 minus its own load. -/
theorem reweight_margins (hL : square L) {W : I → I → I → ℚ} {q : ℚ}
    (ht : (∑ i, ∑ j, ∑ k, W i j k) = q) : margins (reweight L W q) 1 := by
  let m : ℚ := Fintype.card I
  have hm : m ≠ 0 := by
    unfold m
    exact_mod_cast (Fintype.card_pos (α := I)).ne'
  let x : ℚ := 1 + 2 * q / m
  let a := fun i => x - rowLoad W i
  let b := fun j => -colLoad W j
  let c := fun k => -symLoad W k
  obtain ⟨ha, hb, hc⟩ := load_totals ht
  have atotal : ∑ i, a i = m * x - q := by
    unfold a
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ha]
  have btotal : ∑ j, b j = -q := by unfold b; rw [sum_neg_distrib, hb]
  have ctotal : ∑ k, c k = -q := by unfold c; rw [sum_neg_distrib, hc]
  obtain ⟨hr, hj, hk⟩ := linear_margins hL a b c
  change margins (fun i j k => linear L a b c i j k * m⁻¹ + W i j k) 1
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [sum_add_distrib, ← sum_mul, hr, btotal, ctotal]
    change (m * (x - rowLoad W i) + -q + -q) * m⁻¹ + rowLoad W i = 1
    unfold x
    field_simp
    ring
  · intro j
    simp only [sum_add_distrib, ← sum_mul, hj, atotal, ctotal]
    change (m * -colLoad W j + (m * x - q) + -q) * m⁻¹ + colLoad W j = 1
    unfold x
    field_simp
    ring
  · intro k
    simp only [sum_add_distrib, ← sum_mul, hk, atotal, btotal]
    change (m * -symLoad W k + (m * x - q) + -q) * m⁻¹ + symLoad W k = 1
    unfold x
    field_simp
    ring

/-- The added support is taken inside the same physical host. -/
def added (L H : I → I → I → Prop) (i j k : I) : Prop := H i j k ∧ ¬ L i j k

noncomputable def eta (s : ℕ) : ℚ := 1 / (3 * (s : ℚ) + 1)

theorem eta_bounds (s : ℕ) : 0 < eta s ∧ 3 * ((s : ℚ) * eta s) < 1 := by
  have hs : (0 : ℚ) ≤ s := Nat.cast_nonneg _
  have hd : 0 < 3 * (s : ℚ) + 1 := by linarith
  refine ⟨one_div_pos.mpr hd, ?_⟩
  rw [eta, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hd]
  linarith

omit [Nonempty I] in
private theorem load_le {W : I → I → I → ℚ} {q : ℚ}
    (hw : ∀ i j k, 0 ≤ W i j k) (ht : (∑ i, ∑ j, ∑ k, W i j k) = q) (i j k : I) :
    rowLoad W i ≤ q ∧ colLoad W j ≤ q ∧ symLoad W k ≤ q := by
  obtain ⟨hr, hc, hs⟩ := load_totals ht
  have bound (f : I → ℚ) (hf : ∀ v, 0 ≤ f v) (he : ∑ v, f v = q) (v : I) : f v ≤ q :=
    (single_le_sum (fun u _ => hf u) (mem_univ v)).trans_eq he
  refine ⟨bound _ ?_ hr i, bound _ ?_ hc j, bound _ ?_ hs k⟩
  · exact fun r => sum_nonneg fun b _ => sum_nonneg fun c _ => hw r b c
  · exact fun b => sum_nonneg fun r _ => sum_nonneg fun c _ => hw r b c
  · exact fun c => sum_nonneg fun r _ => sum_nonneg fun b _ => hw r b c

omit [Nonempty I] in
/-- On a Latin edge the formula is exactly the one displayed on page 3. -/
theorem old_formula {W : I → I → I → ℚ} {q : ℚ} {i j k : I}
    (h : L i j k) (hz : W i j k = 0) :
    reweight L W q i j k =
      (1 - rowLoad W i - colLoad W j - symLoad W k + 2 * q / Fintype.card I) /
        Fintype.card I := by
  simp only [reweight, linear, ite_eq_left h, hz, add_zero, div_eq_mul_inv]
  ring

/-- For every extension, give each of the s new edges weight 1/(3s+1).
The remaining mass is distributed over the original Latin triples. -/
theorem positive_extension (hL : square L) (sub : ∀ i j k, L i j k → H i j k) :
    Host.fractional true H univ univ univ := by
  let s := (Host.edges (added L H)).card
  let W := indicator (added L H) (eta s)
  let q := (s : ℚ) * eta s
  have ht : (∑ i, ∑ j, ∑ k, W i j k) = q := indicator_total _ _
  obtain ⟨hη, hsmall⟩ := eta_bounds s
  have hw : ∀ i j k, 0 ≤ W i j k := by
    intro i j k
    by_cases h : added L H i j k <;> simp [W, indicator, h, hη.le]
  have hm : (0 : ℚ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hq : 0 ≤ q := mul_nonneg (Nat.cast_nonneg s) hη.le
  have bonus : 0 ≤ 2 * q / Fintype.card I :=
    div_nonneg (mul_nonneg (by norm_num) hq) hm.le
  refine fractional_of_margins (reweight_margins hL ht) ?_ ?_
  · intro i j k hh
    by_cases h : L i j k
    · have hz : W i j k = 0 := by simp [W, indicator, added, h]
      rw [old_formula h hz]
      obtain ⟨hr, hc, hs⟩ := load_le hw ht i j k
      change 3 * q < 1 at hsmall
      exact div_pos (by linarith only [hsmall, bonus, hr, hc, hs]) hm
    · simp [reweight, linear, h, W, indicator, added, hh, hη]
  · intro i j k hn
    have h : ¬ L i j k := fun h => hn (sub i j k h)
    simp [reweight, linear, h, W, indicator, added, hn]

end Primrose.Bounds.Latin
