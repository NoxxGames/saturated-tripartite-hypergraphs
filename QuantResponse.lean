module

public import QuantError

@[expose] public section

/-! Restore the two omitted part sums after applying Slack.op.
The signed and one-sided estimates use the same two sums. -/
namespace Primrose.Sharp.Quant
open Finset Balance Slack

def gap (n η : ℕ) : ℚ := (n:ℚ) - 5*η

theorem gap_pos {n η : ℕ} (hn : 8*η < n) : 0 < gap n η := by
  have h : 5*(η:ℚ) < n := by exact_mod_cast (show 5*η < n by omega)
  exact sub_pos.mpr h

variable {I V : Type} {X : Finset I} {Y Z : Finset V}
  {H : I → V → V → Prop} {n η : ℕ} {p q t : vec I V}

def mass (Y Z : Finset V) (p : vec I V) : ℚ :=
  (∑ j ∈ Y, p (col j)) + ∑ k ∈ Z, p (symb k)

theorem mass_sub (Y Z : Finset V) (p q : vec I V) :
    mass Y Z (p-q) = mass Y Z p - mass Y Z q := by
  simp only [mass, Pi.sub_apply, sum_sub_distrib]
  abel

theorem mass_smul (Y Z : Finset V) (c : ℚ) (p : vec I V) :
    mass Y Z (c • p) = c * mass Y Z p := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_add]

/-- Summing n p + mass over a part and cancelling n gives its potential
sum plus mass. Adding the two estimates bounds three times mass. -/
theorem mass_bounds (hy : Y.card = n) (hz : Z.card = n) (hn : 0 < n)
    {a b : ℚ} (h : ∀ x, a ≤ n*p x + mass Y Z p ∧ n*p x + mass Y Z p ≤ b) :
    2*a ≤ 3*mass Y Z p ∧ 3*mass Y Z p ≤ 2*b := by
  have pos : 0 < (n:ℚ) := Nat.cast_pos.mpr hn
  have part (s : Finset V) (hs : s.card = n) (f : V → Nodes I V) :
      a ≤ (∑ i ∈ s, p (f i)) + mass Y Z p ∧
      (∑ i ∈ s, p (f i)) + mass Y Z p ≤ b := by
    have lo : (∑ _i ∈ s, a) ≤ ∑ i ∈ s, (n*p (f i) + mass Y Z p) :=
      sum_le_sum (fun i _ => (h (f i)).1)
    have hi : (∑ i ∈ s, (n*p (f i) + mass Y Z p)) ≤ ∑ _i ∈ s, b :=
      sum_le_sum (fun i _ => (h (f i)).2)
    simp only [sum_add_distrib, sum_const, hs, nsmul_eq_mul, ← mul_sum, ← mul_add] at lo hi
    exact ⟨le_of_mul_le_mul_left lo pos, le_of_mul_le_mul_left hi pos⟩
  obtain ⟨yl, yu⟩ := part Y hy col
  obtain ⟨zl, zu⟩ := part Z hz symb
  unfold mass at yl yu zl zu ⊢
  constructor <;> linarith only [yl, yu, zl, zu]

variable [DecidableEq I] [DecidableEq V]

/-- An equation on the whole ambient type, with the two part sums added
back on every coordinate. Its restriction to the row part gives the requested
row margins. Equal part totals give the column and symbol margins below. -/
def Response (H : I → V → V → Prop) (X : Finset I) (Y Z : Finset V)
    (n : ℕ) (p t : vec I V) : Prop :=
  ∀ x, op H X Y Z n p x + mass Y Z p = t x

theorem normalize (sol : op H X Y Z n p = fun _ => 1)
    (pos : 0 < 1 + mass Y Z p) :
    Response H X Y Z n ((1 + mass Y Z p)⁻¹ • p) (fun _ => 1) := by
  intro x
  rw [map_smul, sol, Pi.smul_apply, smul_eq_mul, mass_smul, ← mul_add, inv_mul_cancel₀ pos.ne']

/-- Subtract a scalar multiple of the unit response to cancel the two
side sums of the unnormalized solution. -/
theorem adjust (unit : Response H X Y Z n p (fun _ => 1))
    (sol : op H X Y Z n q = t) :
    Response H X Y Z n (q - mass Y Z q • p) t := by
  intro x
  rw [map_sub, map_smul, sol, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mass_sub, mass_smul]
  have eq : op H X Y Z n p x + mass Y Z p = 1 := unit x
  linarith only [congrArg (fun a => mass Y Z q * a) eq]

structure Unit (X : Finset I) (Y Z : Finset V) (w : Table I V) : Prop where
  rows : ∀ i ∈ X, (∑ j ∈ Y, ∑ k ∈ Z, w i j k) = 1
  cols : ∀ j ∈ Y, (∑ i ∈ X, ∑ k ∈ Z, w i j k) = 1
  symbols : ∀ k ∈ Z, (∑ i ∈ X, ∑ j ∈ Y, w i j k) = 1

/-- A unit response minus the response to the extra table's demands,
plus that extra table. All three margins are checked simultaneously. -/
theorem unit_of_eq (hx : X.card = n) (hy : Y.card = n) (hz : Z.card = n) (hn : 0 < n)
    (D : Table I V)
    (h : ∀ x, op H X Y Z n p x + mass Y Z p + margin X Y Z D x = 1) :
    Unit X Y Z (pay H p + D) := by
  let a := ∑ i ∈ X, p (row i)
  let b := ∑ j ∈ Y, p (col j)
  let c := ∑ k ∈ Z, p (symb k)
  have hr (i) (hi : i ∈ X) : margin X Y Z (pay H p + D) (row i) = 1 := by
    have hr : applyOp H X Y Z n p (row i) + mass Y Z p + margin X Y Z D (row i) = 1 := h (row i)
    simp only [row, applyOp, ite_eq_left hi, mass] at hr
    rw [margin_add, row]
    linarith only [hr]
  have hc (j) (hj : j ∈ Y) : margin X Y Z (pay H p + D) (col j) = 1 + a - b := by
    have hc : applyOp H X Y Z n p (col j) + mass Y Z p + margin X Y Z D (col j) = 1 := h (col j)
    simp only [col, applyOp, ite_eq_left hj, mass] at hc
    rw [margin_add, col]
    unfold a b col
    linarith only [hc]
  have hs (k) (hk : k ∈ Z) : margin X Y Z (pay H p + D) (symb k) = 1 + a - c := by
    have hs : applyOp H X Y Z n p (symb k) + mass Y Z p + margin X Y Z D (symb k) = 1 := h (symb k)
    simp only [symb, applyOp, ite_eq_left hk, mass] at hs
    rw [margin_add, symb]
    unfold a c symb
    linarith only [hs]
  obtain ⟨e, f⟩ := Balance.common hx hy hz hn (pay H p + D) _ _ _ hr hc hs
  exact ⟨hr, fun j hj => (hc j hj).trans e.symm, fun k hk => (hs k hk).trans f.symm⟩

theorem Response.unit (h : Response H X Y Z n p (fun _ => 1))
    (hx : X.card = n) (hy : Y.card = n) (hz : Z.card = n) (hn : 0 < n) :
    Unit X Y Z (pay H p) := by
  have h0 (x) : margin X Y Z (0 : Table I V) x = 0 := by
    rcases x with i | j | k <;> simp [margin]
  rw [← add_zero (pay H p)]
  exact unit_of_eq hx hy hz hn 0 (fun x => by rw [h0, add_zero]; exact h x)

theorem Response.correct (h : Response H X Y Z n p (fun _ => 1))
    (hx : X.card = n) (hy : Y.card = n) (hz : Z.card = n) (hn : 0 < n)
    (D : Table I V) (hq : Response H X Y Z n q (margin X Y Z D)) :
    Unit X Y Z (pay H (p-q) + D) := by
  apply unit_of_eq hx hy hz hn
  intro x
  rw [map_sub, Pi.sub_apply, mass_sub]
  linarith only [h x, hq x]

variable [Fintype I] [Fintype V] [Nonempty V]

/-- A demand in [-A,B], with A ≤ B, costs at most (3B+2A)/(3D♯)
per potential. Use A=B for signed demands and A=0 for added edge weights. -/
theorem Response.bound (h : Response H X Y Z n p t)
    (err : ErrorBound H X Y Z n η) (hy : Y.card = n) (hz : Z.card = n)
    (hn : 8*η < n) {A B : ℚ} (hab : A ≤ B) (ht : ∀ x, -A ≤ t x ∧ t x ≤ B) :
    ∀ x, |p x| ≤ (3*B+2*A)/(3*gap n η) := by
  have : Nonempty (Nodes I V) := ⟨col (Classical.arbitrary V)⟩
  obtain ⟨v, _, top⟩ := exists_max_image univ (fun x => |p x|) univ_nonempty
  let M := |p v|
  have box (x) : Box 0 M 1 1 (p x) := by
    have e : |p x| ≤ M := top x (mem_univ x)
    simpa [Box] using abs_le.mp e
  have terms (x) : -A-3*(η:ℚ)*M ≤ n*p x + mass Y Z p ∧
      n*p x + mass Y Z p ≤ B+3*(η:ℚ)*M := by
    have e := err p 0 M le_rfl (abs_nonneg _) box x
    constructor <;> linarith only [e.1, e.2, h x, (ht x).1, (ht x).2]
  have sums := mass_bounds hy hz (by omega) terms
  have lo := (terms v).1
  have hi := (terms v).2
  have bound : M ≤ (3*B+2*A)/(3*gap n η) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) (gap_pos hn))).mpr
    unfold gap
    rcases le_total 0 (p v) with hp | hp
    · have eq : p v = M := (abs_of_nonneg hp).symm
      rw [eq] at hi
      linarith only [hi, sums.1]
    · have eq : p v = -M := by simp [M, abs_of_nonpos hp]
      rw [eq] at lo
      linarith only [lo, sums.2, hab]
  exact fun x => (top x (mem_univ _)).trans bound

end Primrose.Sharp.Quant
