module

public import SharpWeights

@[expose] public section

/-! The cyclic chart of order 4r + 2. All pins will be chosen within
a single matching, with no dependence on which Hall matching is returned. -/
namespace Primrose.Sharp.Cyclic
open Finset Ten

abbrev Side (r : ℕ) := ZMod (4 * r + 2)

def base (r : ℕ) : Side r → Side r :=
  Function.update id 0 ((2 * r + 1 : ℕ) : Side r)

def neutral (r : ℕ) : Side r → Finset (Side r) := fun _ => {0}

theorem base_other (r : ℕ) (i : Side r) (hi : i ≠ 0) : base r i = i :=
  Function.update_of_ne hi _ _

theorem half_twice (r : ℕ) :
    ((2 * r + 1 : ℕ) : Side r) + ((2 * r + 1 : ℕ) : Side r) = 0 := by
  rw [← Nat.cast_add, show 2 * r + 1 + (2 * r + 1) = 4 * r + 2 by omega]
  exact ZMod.natCast_self _

/-- Sum the actual labels, converting the residue system to the range 0,...,m-1. -/
theorem sum_even (m t : ℕ) [NeZero m] (ht : 2 * t = m) :
    (∑ i : ZMod m, i) = (t : ZMod m) := by
  let e : Fin m ≃ ZMod m := {
    toFun := fun i => (i.val : ZMod m)
    invFun := fun i => ⟨i.val, i.val_lt⟩
    left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
    right_inv := fun i => ZMod.natCast_zmod_val i }
  have s : (∑ i : Fin m, (i.val : ZMod m)) = ∑ i : ZMod m, i := e.sum_comp id
  have arith : (∑ i ∈ range m, i) = t * (m - 1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
    rw [sum_range_id_mul_two, Nat.mul_right_comm t (m - 1) 2, Nat.mul_comm t 2, ht]
  rw [← s, Fin.sum_univ_eq_sum_range (fun i => (i : ZMod m)) m,
    ← Nat.cast_sum, arith, Nat.cast_mul, Nat.cast_sub (NeZero.pos m),
    ZMod.natCast_self, Nat.cast_one, zero_sub, mul_neg, mul_one]
  apply neg_eq_of_add_eq_zero_left
  rw [← Nat.cast_add, ← two_mul, ht, ZMod.natCast_self]

theorem sum_labels (r : ℕ) : (∑ i : Side r, i) = ((2 * r + 1 : ℕ) : Side r) :=
  sum_even _ _ (by omega)

theorem sum_base (r : ℕ) : (∑ i, base r i) = 0 := by
  have s := sum_erase_add univ (fun i : Side r => i) (mem_univ 0)
  rw [add_zero, sum_labels] at s
  rw [base, sum_update_of_mem (mem_univ _), sdiff_singleton_eq_erase]
  exact (congrArg (fun x => ((2 * r + 1 : ℕ) : Side r) + x) s).trans (half_twice r)

theorem hall_matching (r : ℕ) : ∃ y z : Side r ≃ Side r, ∀ i, z i - y i = base r i :=
  Displacement.hall rfl (base r) (sum_base r)

def parity (r : ℕ) : Side r →+* ZMod 2 :=
  ZMod.castHom (show 2 ∣ 4 * r + 2 from ⟨2 * r + 1, by omega⟩) (ZMod 2)

theorem changed_odd (r : ℕ) : parity r (base r 0) ≠ 0 := by
  rw [base, Function.update_self, map_natCast, Ne, ZMod.natCast_eq_zero_iff]
  omega

theorem changed (r : ℕ) : base r 0 ≠ 0 := fun h =>
  changed_odd r (by rw [h, map_zero])

variable {r : ℕ}

def evens (X : Finset (Side r)) := X.filter fun x => parity r x = 0
def evenRows (X : Finset (Side r)) := X.filter fun i => parity r (base r i) = 0
def oddRows (X : Finset (Side r)) := X.filter fun i => parity r (base r i) ≠ 0

def pins (y z : Side r ≃ Side r) : Finset (Side r) :=
  univ.filter fun i => parity r (y i) = 0 ∧ parity r (z i) = 0

theorem evens_card (r : ℕ) : (evens (univ : Finset (Side r))).card = 2 * r + 1 := by
  let b := fun x : Side r => if parity r x = 0 then 1 else 0
  have pair (x : Side r) : b x + b (x + 1) = 1 := by
    unfold b
    rw [map_add, map_one]
    exact (show ∀ a : ZMod 2,
      (if a = 0 then 1 else 0) + (if a + 1 = 0 then 1 else 0) = 1 by decide) _
  have shift : (∑ x, b (x + 1)) = ∑ x, b x := Equiv.sum_comp (Equiv.addRight (1 : Side r)) b
  have count : (∑ x, (b x + b (x + 1))) = 4 * r + 2 := by
    simp only [pair, sum_const, card_univ, ZMod.card, smul_eq_mul, mul_one]
  rw [sum_add_distrib, shift] at count
  rw [evens, card_filter]
  change (∑ x, b x) = _
  omega

theorem evenRows_card (r : ℕ) : (evenRows (univ : Finset (Side r))).card = 2 * r := by
  have he : evenRows (univ : Finset (Side r)) = (evens univ).erase 0 := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp [evenRows, changed_odd]
    · simp [evenRows, evens, hi, base_other r i hi]
  rw [he, card_erase_of_mem (by simp [evens]), evens_card]
  omega

theorem oddRows_card (r : ℕ) : (oddRows (univ : Finset (Side r))).card = 2 * r + 2 := by
  have h : (evenRows (univ : Finset (Side r))).card + (oddRows univ).card =
      (univ : Finset (Side r)).card :=
    card_filter_add_card_filter_not (fun i => parity r (base r i) = 0)
  rw [evenRows_card, card_univ, ZMod.card] at h
  omega

theorem parity_count (i j k : Side r) (h : k - j = base r i) :
    (if parity r j = 0 then 1 else 0) + (if parity r k = 0 then 1 else 0) =
    (if parity r (base r i) ≠ 0 then 1 else 0) +
      2 * (if parity r j = 0 ∧ parity r k = 0 then 1 else 0) := by
  rw [← h, map_sub]
  exact (show ∀ a b : ZMod 2,
    (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) =
    (if b - a ≠ 0 then 1 else 0) + 2 * (if a = 0 ∧ b = 0 then 1 else 0) by decide) _ _

theorem pins_card (y z : Side r ≃ Side r) (hd : ∀ i, z i - y i = base r i) :
    (pins y z).card = r := by
  have count (e : Side r ≃ Side r) : (∑ i, if parity r (e i) = 0 then 1 else 0) =
      2 * r + 1 := by
    rw [e.sum_comp (fun x => if parity r x = 0 then 1 else 0), ← card_filter]
    exact evens_card r
  have eq := sum_congr (s₁ := univ) rfl
    (fun i _ => parity_count i (y i) (z i) (hd i))
  rw [sum_add_distrib, count y, count z, sum_add_distrib, ← mul_sum,
      ← card_filter, ← card_filter] at eq
  change 2 * r + 1 + (2 * r + 1) = (oddRows univ).card + 2 * (pins y z).card at eq
  rw [oddRows_card] at eq
  omega

end Primrose.Sharp.Cyclic
