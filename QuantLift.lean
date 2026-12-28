module

public import QuantWeights

@[expose] public section

/-! Physical interpretation of the response estimates. A balanced right
side recovers all three prescribed margins on the surviving box. -/
namespace Primrose.Sharp.Quant
open Finset Balance Slack

variable {I V : Type} {H : I → V → V → Prop} {X : Finset I} {Y Z : Finset V}
  {n η : ℕ} {l v p q t : vec I V}

def Balanced (X : Finset I) (Y Z : Finset V) (t : vec I V) : Prop :=
  (∑ i ∈ X, t (row i)) = (∑ j ∈ Y, t (col j)) ∧
  (∑ i ∈ X, t (row i)) = (∑ k ∈ Z, t (symb k))

def Margins (X : Finset I) (Y Z : Finset V) (w : Table I V) (t : vec I V) : Prop :=
  (∀ i ∈ X, margin X Y Z w (row i) = t (row i)) ∧
  (∀ j ∈ Y, margin X Y Z w (col j) = t (col j)) ∧
  (∀ k ∈ Z, margin X Y Z w (symb k) = t (symb k))

theorem balanced_margin (X : Finset I) (Y Z : Finset V) (w : Table I V) :
    Balanced X Y Z (margin X Y Z w) := by
  simp only [Balanced, row, col, symb, margin]
  constructor
  · exact sum_comm
  · rw [sum_comm (s := Z)]
    exact sum_congr rfl fun _ _ => sum_comm

private theorem constant_gap (s : Finset V) (f g : V → ℚ) (c : ℚ)
    (hs : s.card = n) (hn : 0 < n)
    (eq : ∀ i ∈ s, f i = g i + c) (total : (∑ i ∈ s, f i) = ∑ i ∈ s, g i) : c = 0 := by
  rw [sum_congr rfl eq, sum_add_distrib, sum_const, hs, nsmul_eq_mul, add_eq_left] at total
  exact (mul_eq_zero.mp total).resolve_left (Nat.cast_pos.mpr hn).ne'

variable [DecidableEq I] [DecidableEq V]

/-- The constant discrepancy on each of the other two parts is zero
because its total is zero and each part is nonempty. -/
theorem Response.gram (h : Response H X Y Z n p t) (ht : Balanced X Y Z t)
    (hy : Y.card = n) (hz : Z.card = n) (hn : 0 < n) :
    Balanced X Y Z p ∧ Margins X Y Z (pay H p) t := by
  let a := ∑ i ∈ X, p (row i)
  let b := ∑ j ∈ Y, p (col j)
  let c := ∑ k ∈ Z, p (symb k)
  have hr (i) (hi : i ∈ X) : margin X Y Z (pay H p) (row i) = t (row i) := by
    have h' : applyOp H X Y Z n p (row i) + mass Y Z p = t (row i) := h (row i)
    simp only [row, applyOp, ite_eq_left hi, mass] at h'
    unfold row
    linarith only [h']
  have hc (j) (hj : j ∈ Y) : margin X Y Z (pay H p) (col j) = t (col j) + (a-b) := by
    have h' : applyOp H X Y Z n p (col j) + mass Y Z p = t (col j) := h (col j)
    simp only [col, applyOp, ite_eq_left hj, mass] at h'
    unfold a b col
    linarith only [h']
  have hs (k) (hk : k ∈ Z) : margin X Y Z (pay H p) (symb k) = t (symb k) + (a-c) := by
    have h' : applyOp H X Y Z n p (symb k) + mass Y Z p = t (symb k) := h (symb k)
    simp only [symb, applyOp, ite_eq_left hk, mass] at h'
    unfold a c symb
    linarith only [h']
  have eq := balanced_margin X Y Z (pay H p)
  have e := sum_congr rfl hr
  have eb := constant_gap Y _ _ _ hy hn hc (eq.1.symm.trans (e.trans ht.1))
  have ec := constant_gap Z _ _ _ hz hn hs (eq.2.symm.trans (e.trans ht.2))
  refine ⟨⟨sub_eq_zero.mp eb, sub_eq_zero.mp ec⟩, hr, ?_, ?_⟩
  · intro j hj
    rw [hc j hj, eb, add_zero]
  · intro k hk
    rw [hs k hk, ec, add_zero]

variable [Fintype I] [Fintype V] [Nonempty V]

/-- Rational balanced right sides with signs. Here pay H is the transpose
incidence map on the allowed edges, and margin is the incidence map. -/
theorem signed_lift (ctrl : Control H X Y Z n l v) (err : ErrorBound H X Y Z n η)
    (hy : Y.card = n) (hz : Z.card = n) (hη : 1 ≤ η) (hn : 8*η < n)
    (ht : Balanced X Y Z t) {B : ℚ} (hB : ∀ x, |t x| ≤ B) :
    ∃ q, Balanced X Y Z q ∧ Margins X Y Z (pay H q) t ∧
      ∀ x, |q x| ≤ 5*B/(3*gap n η) := by
  obtain ⟨_, one, _⟩ := neutral_response ctrl err hy hz hη hn
  obtain ⟨q, h, bound⟩ := one.signed_bound ctrl err hy hz hn t hB
  obtain ⟨b, m⟩ := h.gram ht hy hz (by omega)
  exact ⟨q,b,m,bound⟩

theorem nonnegative_lift (ctrl : Control H X Y Z n l v) (err : ErrorBound H X Y Z n η)
    (hy : Y.card = n) (hz : Z.card = n) (hη : 1 ≤ η) (hn : 8*η < n)
    (ht : Balanced X Y Z t) {B : ℚ} (hb : 0 ≤ B) (hB : ∀ x, 0 ≤ t x ∧ t x ≤ B) :
    ∃ q, Balanced X Y Z q ∧ Margins X Y Z (pay H q) t ∧ ∀ x, |q x| ≤ B/gap n η := by
  obtain ⟨_, one, _⟩ := neutral_response ctrl err hy hz hη hn
  obtain ⟨q, h, bound⟩ := one.solve_bound ctrl err hy hz hn t hb (by simpa using hB)
  obtain ⟨b, m⟩ := h.gram ht hy hz (by omega)
  rw [mul_zero, add_zero, mul_div_mul_left _ _ (by norm_num : (3:ℚ) ≠ 0)] at bound
  exact ⟨q,b,m,bound⟩

end Primrose.Sharp.Quant
