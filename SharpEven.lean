module

public import SharpKlein
public import SharpCyclic

@[expose] public section

/-! Even r. All new offsets occur on pinned rows. Their total is the
nonzero element of order two in the cyclic coordinate. -/
namespace Primrose.Sharp.Klein.EvenCase
open Finset Ten

variable {r : ℕ} [NeZero r]

def offsets (i : V r) : Finset (V r) :=
  if i.1 = 0 then {0, (0, -i.2)} else {0}

theorem placement (r : ℕ) [NeZero r] : Placement r offsets id id := by
  refine ⟨?_, ⟨Function.injective_id.injOn, Function.injective_id.injOn, ?_⟩,
    image_id, image_id, ?_⟩
  · intro i
    unfold offsets
    split <;> simp
  · intro i hi
    have h := (mem_pins _).mp hi
    simp [offsets, offset, h, Prod.ext_iff]
  · intro i hi
    exact ite_eq_right ((mem_X _).mp hi)

theorem half_sum (hr : Even r) :
    (∑ i : ZMod r, i) = ((r/2 : ℕ) : ZMod r) :=
  Cyclic.sum_even _ _ (Nat.two_mul_div_two_of_even hr)

omit [NeZero r] in
theorem half_neg (hr : Even r) :
    -((r/2 : ℕ) : ZMod r) = ((r/2 : ℕ) : ZMod r) := by
  apply neg_eq_of_add_eq_zero_left
  rw [← Nat.cast_add, ← two_mul, Nat.two_mul_div_two_of_even hr, ZMod.natCast_self]

theorem half_ne (r : ℕ) [NeZero r] (hr : Even r) : ((r/2 : ℕ) : ZMod r) ≠ 0 := by
  have hp := NeZero.pos r
  have he := Nat.two_mul_div_two_of_even hr
  intro hz
  have h := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt (show r/2 < r by omega), ZMod.val_zero] at h
  omega

theorem target_zero (hr : Even r) : target (id : V r → V r) = 0 := by
  rw [target, neg_eq_zero]
  apply Prod.ext
  · rw [Prod.fst_sum, Fintype.sum_prod_type]
    simp only [id_eq, sum_const, card_univ]
    change (∑ a : Q, Fintype.card (ZMod r) • a) = (0 : Q)
    rw [← smul_sum, show (∑ a : Q, a) = 0 by decide, smul_zero]
  · rw [Prod.snd_sum, Fintype.sum_prod_type]
    change (∑ _ : Q, ∑ i : ZMod r, i) = (0 : ZMod r)
    rw [sum_const, card_univ, show Fintype.card Q = 4 by decide, half_sum hr,
      nsmul_eq_mul, ← Nat.cast_mul, show 4 * (r/2) = 2*r by
        have := Nat.two_mul_div_two_of_even hr
        omega, Nat.cast_mul, ZMod.natCast_self, mul_zero]

theorem forced_charge (hr : Even r) :
    (∑ i ∈ pins r, offset id i (id i) (id i)) = (0, ((r/2 : ℕ) : ZMod r)) := by
  rw [pins, sum_product, sum_singleton]
  apply Prod.ext
  · simp [Prod.fst_sum, offset]
  · simp [Prod.snd_sum, offset]
    change (∑ i : ZMod r, -i) = _
    rw [sum_neg_distrib, half_sum hr, half_neg hr]

theorem generated_zero (r : ℕ) [NeZero r] :
    generated offsets (univ \ pins r) = ⊥ := by
  rw [survivor, generated]
  apply le_bot_iff.mp
  apply (AddSubgroup.closure_le _).mpr
  rintro x ⟨i, hi, hx⟩
  rw [(placement r).neutral i hi, mem_singleton] at hx
  exact AddSubgroup.mem_bot.mpr hx

theorem fails_charge (hr : Even r) :
    target (id : V r → V r) - (∑ i ∈ pins r, offset id i (id i) (id i)) ∉
      generated offsets (univ \ pins r) := by
  rw [target_zero hr, forced_charge hr, generated_zero, AddSubgroup.mem_bot, zero_sub,
    neg_eq_zero]
  exact fun he => half_ne r hr (congrArg Prod.snd he)

theorem no_signed (hr : Even r) : ¬ Damage.signed id offsets (pins r) id id Damage.empty :=
  fun h => fails_charge hr (signed_charge (placement r).legal ((Damage.zero_signed ..).mp h))

theorem counterexample (hr : Even r) :
    Fintype.card (V r) = 4*r ∧ (pins r).card = r ∧
    Placement r offsets id id ∧
    Damage.positive id offsets (pins r) id id Damage.empty ∧
    ¬ Damage.signed id offsets (pins r) id id Damage.empty ∧
    ¬ realRank id (pins r) id id Damage.empty :=
  ⟨side r, pin_size r, placement r, (placement r).positive, no_signed hr, (placement r).rank⟩

end Primrose.Sharp.Klein.EvenCase
