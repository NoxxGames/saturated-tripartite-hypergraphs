module

public import SharpOdd

@[expose] public section

/-! The relations in the quotient by the actual real neutral incidence span.
Summing over a free cyclic coordinate removes the translation, so each live
row or column class only depends on its first coordinate. -/
namespace Primrose.Sharp.Klein
open Finset Slack Balance
open OddCase (step)

def other (a : Q) := a + step a

theorem companions : ∀ a : Q, a ≠ 0 →
    step a ≠ 0 ∧ other a ≠ 0 ∧ a = step a + other a := by decide

set_option synthInstance.maxSize 256 in
theorem partners : ∀ a b c : Q, a ≠ 0 → b ≠ 0 → c ≠ 0 → c = a+b →
    (a = step c ∧ b = other c) ∨ (a = other c ∧ b = step c) := by decide

theorem sum_ne : ∀ a b : Q, a ≠ b → a + b ≠ 0 := by decide

variable {r : ℕ} [NeZero r]

noncomputable def columns (r : ℕ) [NeZero r] : Submodule ℝ (Plane (V r) (V r)) :=
  Submodule.span ℝ {e | ∃ i ∈ X r, ∃ j ∈ X r, ∃ k ∈ X r,
    live id Damage.empty i j k ∧ e = edgeVector i j k}

abbrev W (r : ℕ) [NeZero r] := Plane (V r) (V r) ⧸ columns r

noncomputable def P (a : Q) (i : ZMod r) : W r := (columns r).mkQ (unitV (row (a, i)))
noncomputable def B (b : Q) (j : ZMod r) : W r := (columns r).mkQ (unitV (col (b, j)))
noncomputable def C (c : Q) (k : ZMod r) : W r := (columns r).mkQ (unitV (symb (c, k)))

theorem triple {a b c : Q} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (eq : c = a + b)
    (i j : ZMod r) : P a i + B b j + C c (i+j) = 0 := by
  rw [P, B, C, ← map_add, ← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨(a,i), (mem_X _).mpr ha, (b,j), (mem_X _).mpr hb,
    (c,i+j), (mem_X _).mpr hc, ⟨Prod.ext eq rfl, fun h => h⟩, rfl⟩

private theorem constant {M : Type} [AddCommGroup M] [Module ℝ M]
    (f g h : ZMod r → M) (eq : ∀ i j, f i + g j + h (i+j) = 0)
    (i : ZMod r) : f i = f 0 := by
  have acc (t : ZMod r) : (r : ℝ) • f t + (∑ j, g j) + ∑ j, h j = 0 := by
    have shift : (∑ j, h (t+j)) = ∑ j, h j := Equiv.sum_comp (Equiv.addLeft t) h
    have hs : (∑ j, (f t + g j + h (t+j))) = 0 := sum_eq_zero fun j _ => eq t j
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, ZMod.card, shift] at hs
    rw [Nat.cast_smul_eq_nsmul]
    exact hs
  apply smul_right_injective M (show (r : ℝ) ≠ 0 from (Nat.cast_pos.mpr (NeZero.pos r)).ne')
  exact add_right_cancel (add_right_cancel ((acc i).trans (acc 0).symm))

theorem P_const {a : Q} (ha : a ≠ 0) (i : ZMod r) : P a i = P a 0 := by
  obtain ⟨hb, hc, _⟩ := companions a ha
  exact constant (P a) (B (step a)) (C (other a)) (triple ha hb hc rfl) i

theorem B_const {b : Q} (hb : b ≠ 0) (j : ZMod r) : B b j = B b 0 := by
  obtain ⟨ha, hc, _⟩ := companions b hb
  apply constant (B b) (P (step b)) (C (other b)) _ j
  intro y x
  rw [add_comm (B b y), add_comm y x]
  exact triple ha hb hc (add_comm b _) x y

def anchor : Q := (1, 0)
theorem anchor_ne : anchor ≠ 0 := by decide

noncomputable def delta (r : ℕ) [NeZero r] : W r := P anchor 0 - B anchor 0

/-- Exchange the two input labels to see that P minus B is independent of the label. -/
theorem P_form {a : Q} (ha : a ≠ 0) (i : ZMod r) : P a i = B a 0 + delta r := by
  have swap : P a (0 : ZMod r) + B anchor 0 = P anchor 0 + B a 0 := by
    by_cases h : a = anchor
    · rw [h]
    have hc := sum_ne _ _ h
    exact add_right_cancel ((triple ha anchor_ne hc rfl (0 : ZMod r) 0).trans
      (triple anchor_ne ha hc (add_comm a anchor) 0 0).symm)
  rw [P_const ha i, delta]
  calc
    P a (0 : ZMod r) = P a 0 + B anchor 0 - B anchor 0 := (add_sub_cancel_right ..).symm
    _ = _ := by rw [swap]; abel

theorem C_form {c : Q} (hc : c ≠ 0) (k : ZMod r) :
    C c k = -(B (step c) 0 + B (other c) 0 + delta r) := by
  obtain ⟨ha, hb, eq⟩ := companions c hc
  have h := triple ha hb hc eq 0 k
  rw [zero_add, P_form ha, B_const hb] at h
  rw [eq_neg_of_add_eq_zero_right h]
  abel

end Primrose.Sharp.Klein
