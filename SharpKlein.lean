module

public import SharpRank
public import SharpDegrees

@[expose] public section

/-! The common survivor box of the two examples on the Klein four group
times a cyclic group. Only the choice of offsets and pins depends on parity. -/
namespace Primrose.Sharp.Klein
open Finset Ten

abbrev Q := ZMod 2 × ZMod 2
abbrev V (r : ℕ) := Q × ZMod r
def A : Finset Q := univ.erase 0
def D (a b c : Q) : Prop := c = a + b
local instance decD (a b c : Q) : Decidable (D a b c) := by unfold D; infer_instance

def pins (r : ℕ) [NeZero r] : Finset (V r) := {0} ×ˢ univ
def X (r : ℕ) [NeZero r] : Finset (V r) := A ×ˢ univ

variable {r : ℕ} [NeZero r]

theorem side (r : ℕ) [NeZero r] : Fintype.card (V r) = 4*r := by
  simp [V, Q, ZMod.card]

theorem pin_size (r : ℕ) [NeZero r] : (pins r).card = r := by
  simp [pins, ZMod.card]

theorem X_size (r : ℕ) [NeZero r] : (X r).card = 3*r := by
  rw [X, card_product, card_univ, ZMod.card, show A.card = 3 by decide]

theorem mem_pins (i : V r) : i ∈ pins r ↔ i.1 = 0 := by
  simp only [pins, mem_product, mem_singleton, mem_univ, and_true]

theorem mem_X (i : V r) : i ∈ X r ↔ i.1 ≠ 0 := by
  simp only [X, A, mem_product, mem_erase, mem_univ, and_true]

theorem survivor (r : ℕ) [NeZero r] : univ \ pins r = X r := by
  ext i
  simp only [mem_sdiff, mem_univ, true_and, mem_pins, mem_X]

theorem degrees (r : ℕ) [NeZero r] :
    Degrees (X r) (liftEdge D) (fun _ => 2 * r) := by
  have h := lift_degrees (ZMod r) A D (fun _ => 2) (by decide)
  simpa only [X, ZMod.card] using h

omit [NeZero r] in
theorem lift_iff (i j k : V r) : liftEdge D i j k ↔ k = i + j :=
  ⟨fun h => Prod.ext h.1 h.2, by rintro rfl; exact ⟨rfl, rfl⟩⟩

theorem distinct : ∀ a b c : Q, a ≠ 0 → b ≠ 0 → c ≠ 0 → c = a+b →
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by decide

/-- All three nonzero quotient labels occur once in each surviving edge. -/
def mark (a : Q) : ℤ := if a = (1, 0) then 1 else 0

theorem relation : ∀ a b c : Q, a ≠ 0 → b ≠ 0 → c ≠ 0 → c = a+b →
    mark a + mark b + (mark c - 1) = 0 := by decide

theorem rank_box (r : ℕ) [NeZero r] :
    ¬ Slack.RealSpan (Slack.live (id : V r → V r) Damage.empty) (X r) (X r) (X r) := by
  let t : V r := ((1, 0), 0)
  have ht : t ∈ X r := (mem_X t).mpr (show ((1, 0) : Q) ≠ 0 by decide)
  apply outside_span (fun i => mark i.1) (fun j => mark j.1) (fun k => mark k.1 - 1)
    _ ht ht ht (by change mark (1,0) + mark (1,0) + (mark (1,0) - 1) ≠ 0; decide)
  intro i hi j hj k hk he
  exact relation _ _ _ ((mem_X i).mp hi) ((mem_X j).mp hj) ((mem_X k).mp hk)
    (congrArg Prod.fst he.1)

structure Placement (r : ℕ) [NeZero r] (S : V r → Finset (V r)) (y z : V r → V r) : Prop where
  zero : ∀ i, 0 ∈ S i
  legal : Ten.legal id S (pins r) y z
  col : (pins r).image y = pins r
  symb : (pins r).image z = pins r
  neutral : ∀ i ∈ X r, S i = {0}

variable {S : V r → Finset (V r)} {y z : V r → V r}

theorem Placement.rank (hp : Placement r S y z) :
    ¬ realRank id (pins r) y z Damage.empty := by
  rw [realRank, hp.col, hp.symb, survivor]
  exact rank_box r

theorem Placement.support (hp : Placement r S y z) (i : V r) (hi : i ∈ X r) (j k : V r) :
    member id S i j k ↔ liftEdge D i j k := by
  rw [lift_iff, member, hp.neutral i hi, mem_singleton, offset, sub_eq_zero, sub_eq_iff_eq_add]
  rfl

theorem Placement.positive (hp : Placement r S y z) :
    Damage.positive id S (pins r) y z Damage.empty := by
  simp only [Damage.positive, hp.col, hp.symb, survivor, Damage.empty, not_false_eq_true, and_true]
  have n : 0 < 2 * r := by have := NeZero.pos r; omega
  have hw := flat_unit (degrees r) n
  refine ⟨flat (liftEdge D) (2*r), ?_, hw.row, hw.col, hw.symb⟩
  intro i hi j hj k hk
  rw [hp.support i hi]
  exact ⟨flat_pos n, fun he => by simp [flat, he]⟩

theorem Placement.fractional (hp : Placement r S y z) :
    Primrose.fractional true id S (X r) (X r) (X r) := by
  have h := Damage.zero_positive _ _ _ _ _ hp.positive
  rwa [hp.col, hp.symb, survivor] at h

end Primrose.Sharp.Klein
