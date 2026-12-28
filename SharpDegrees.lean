module

public import SharpWeights

@[expose] public section

/-! Both product examples use the same counting argument. For a fixed pair
of allowed quotient labels, one free cyclic coordinate determines the other. -/
namespace Primrose.Sharp
open Finset

variable {V Q R : Type}

open Classical in
noncomputable def degree (X : Finset V) (F : V → V → Prop) : ℕ :=
  ((X ×ˢ X).filter fun p => F p.1 p.2).card

structure Degrees (X : Finset V) (E : V → V → V → Prop) (d : V → ℕ) : Prop where
  row : ∀ x ∈ X, degree X (E x) = d x
  col : ∀ y ∈ X, degree X (fun x z => E x y z) = d y
  symb : ∀ z ∈ X, degree X (fun x y => E x y z) = d z

def count (A : Finset Q) (D : Q → Q → Prop) [DecidableRel D] : ℕ :=
  ((A ×ˢ A).filter fun p => D p.1 p.2).card

theorem fiber_degree [Fintype R] (A : Finset Q)
    (F : Q × R → Q × R → Prop) (D : Q → Q → Prop) [DecidableRel D] (g : R → R)
    (h : ∀ a b, F a b ↔ D a.1 b.1 ∧ b.2 = g a.2) :
    degree (A ×ˢ univ) F = count A D * Fintype.card R := by
  classical
  have e (a i b) : (∑ j, if F (a, i) (b, j) then 1 else 0) = if D a b then 1 else 0 := by
    by_cases hd : D a b <;> simp [h, hd]
  simp only [degree, count, card_filter, sum_product, e]
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  let n := ∑ b ∈ A, if D a b then 1 else 0
  change (∑ _ : R, n) = n * Fintype.card R
  rw [sum_const, card_univ, smul_eq_mul, mul_comm]

def liftEdge [Add R] (D : Q → Q → Q → Prop) (x y z : Q × R) : Prop :=
  D x.1 y.1 z.1 ∧ z.2 = x.2 + y.2

theorem lift_degrees (R : Type) [Fintype R] [AddCommGroup R] (A : Finset Q)
    (D : Q → Q → Q → Prop) [∀ i j k, Decidable (D i j k)] (d : Q → ℕ)
    (h : ∀ i ∈ A, count A (D i) = d i ∧
      count A (fun a b => D a i b) = d i ∧ count A (fun a b => D a b i) = d i) :
    Degrees (A ×ˢ (univ : Finset R)) (liftEdge D) (fun x => d x.1 * Fintype.card R) := by
  constructor
  · intro i hi
    rw [fiber_degree A _ (D i.1) (fun j => i.2 + j) (by intros; rfl),
      (h i.1 (mem_product.mp hi).1).1]
  · intro j hj
    rw [fiber_degree A _ (fun a b => D a j.1 b) (fun i => i + j.2) (by intros; rfl),
      (h j.1 (mem_product.mp hj).1).2.1]
  · intro k hk
    rw [fiber_degree A _ (fun a b => D a b k.1) (fun i => k.2 - i) (by
      intro a b
      rw [liftEdge, eq_sub_iff_add_eq, add_comm b.2 a.2, eq_comm (a := k.2)]),
      (h k.1 (mem_product.mp hk).1).2.2]

open Classical in
noncomputable def flat (E : V → V → V → Prop) (n : ℕ) (a b c : V) : ℚ :=
  if E a b c then (n : ℚ)⁻¹ else 0

theorem flat_pos {E : V → V → V → Prop} {n : ℕ} (hn : 0 < n)
    {a b c} (h : E a b c) : 0 < flat E n a b c := by
  simp only [flat, ite_eq_left h]
  exact inv_pos.mpr (Nat.cast_pos.mpr hn)

open Classical in
private theorem flat_sum (X : Finset V) (F : V → V → Prop) {n : ℕ}
    (h : degree X F = n) (hn : 0 < n) :
    (∑ a ∈ X, ∑ b ∈ X, if F a b then (n : ℚ)⁻¹ else 0) = 1 := by
  unfold degree at h
  rw [← sum_product' (f := fun i j => if F i j then (n : ℚ)⁻¹ else 0)]
  rw [← sum_filter, sum_const, h, nsmul_eq_mul, mul_inv_cancel₀]
  exact (Nat.cast_pos.mpr hn).ne'

theorem flat_unit {X : Finset V} {E : V → V → V → Prop} {n : ℕ}
    (d : Degrees X E (fun _ => n)) (hn : 0 < n) : UnitOn X X X E (flat E n) := by
  refine ⟨?_, fun i hi => flat_sum X _ (d.row i hi) hn,
    fun j hj => flat_sum X _ (d.col j hj) hn, fun k hk => flat_sum X _ (d.symb k hk) hn⟩
  intro i _ j _ k _
  by_cases he : E i j k
  · exact ⟨(flat_pos hn he).le, fun _ => he⟩
  · simp [flat, he]

end Primrose.Sharp
