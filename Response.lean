module

public import Physical
public import SignedTen
public import Shadow

@[expose] public section

/-!
# Lifting the two attainment conditions to the physical tests

Every vertex of the remaining board can be met by a neutral triple. Use
the recursive definition of test for all three kinds of pivot separately.
No choice of future rows or future replies is supplied to the strategy.
-/
namespace Primrose
open Finset Ten

namespace Ten

theorem weaken_fractional {I V : Type} [AddCommGroup V] {a : I → V} {S : I → Finset V}
    {X : Finset I} {Y Z : Finset V} (hp : fractional true a S X Y Z) :
    fractional false a S X Y Z := by
  obtain ⟨w,f,h⟩ := hp
  refine ⟨w,?_,h⟩
  intro i hi j hj k hk
  obtain ⟨p,s,_⟩ := f i hi j hj k hk
  exact ⟨p,s,by simp⟩

variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
variable [AddCommGroup V] [Module (ZMod 2) V]
variable {a : I → V} {S : I → Finset V} {T : Finset I} {y z : I → V}

/-- All histories through the given depth on which the original charge
is unchanged pass the full vertex game to the remaining depth. -/
theorem neutral_game (e : I ≃ V) (b : I) (ha : ∀ i, i ≠ b → a i = e i)
    (hz : ∀ i, 0 ∈ S i) (l : ℕ) (hsize : 4 * l + 4 ≤ Fintype.card V)
    (stable : ∀ T : Finset I, T.card ≤ l → target a ∈ space S (univ \ T))
    (pos : positiveThrough a S l)
    (n : ℕ) (bound : T.card + n ≤ l) (hl : legal a S T y z)
    (neutral : charge a T y z = target a) : test a S n T y z := by
  induction n generalizing T y z with
  | zero =>
    have small : T.card ≤ l := by omega
    have hq : charge a T y z ∈ space S (univ \ T) := by rw [neutral]; exact stable T small
    have hf := weaken_fractional (pos T small y z hl)
    have hy : (univ \ T).card = (univ \ T.image y).card := by
      rw [card_univ_sdiff, card_univ_sdiff, Fintype.card_congr e, card_image_of_injOn hl.1]
    have hsym : (univ \ T).card = (univ \ T.image z).card := by
      rw [card_univ_sdiff, card_univ_sdiff, Fintype.card_congr e, card_image_of_injOn hl.2.1]
    rw [test]
    exact ⟨signed_of_space e b ha hz hl (by omega) hq, hf, fractional_pairTests hy hsym hf⟩
  | succ n ih =>
    have step (i : I) (j k : V) (hi : i ∉ T) (hj : j ∉ T.image y)
        (hk : k ∉ T.image z) (he : k = a i + j) :
        member a S i j k ∧ test a S n (insert i T) (Function.update y i j)
          (Function.update z i k) := by
      have hn : offset a i j k = 0 := by simp [offset,he]
      have hm : member a S i j k := by rw [member,hn];exact hz i
      refine ⟨hm,ih (by rw [card_insert_of_notMem hi]; omega) (legal_step hl hi hj hk hm) ?_⟩
      rw [charge_step hi, hn, sub_zero, neutral]
    let A := insert (e b) (T.image e)
    have hd : Dense A (T.image y) (T.image z) T.card := baseline_dense e b (by omega) y z
    have rows := hd.rows
    have cols := hd.cols
    have syms := hd.syms
    rw [test]
    refine ⟨?_,?_,?_⟩
    · intro i hi
      obtain ⟨j,hj,hk⟩ := hd.contact (a i)
      exact ⟨j,a i + j,hi,hj,hk,step i j _ hi hj hk rfl⟩
    · intro j hj
      obtain ⟨x,hx,hk,_,_⟩ := avoid_four A (T.image z) ∅ ∅ (Equiv.refl V) (Equiv.addRight j)
        (Equiv.refl V) (Equiv.refl V) (by rw [card_empty];omega)
      obtain ⟨i,hi,he⟩ := representatives e b ha T x hx
      have h : x+j = a i+j := by rw [he]
      exact ⟨i,x+j,hi,hj,hk,step i j _ hi hj hk h⟩
    · intro k hk
      obtain ⟨x,hx,hj,_,_⟩ := avoid_four A (T.image y) ∅ ∅ (Equiv.refl V) (Equiv.subLeft k)
        (Equiv.refl V) (Equiv.refl V) (by rw [card_empty];omega)
      obtain ⟨i,hi,he⟩ := representatives e b ha T x hx
      have h : k = a i + (k-x) := by rw [he];abel
      exact ⟨i,k-x,hi,hj,hk,step i _ k hi hj hk h⟩

end Ten

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
variable [AddCommGroup V] [Module (ZMod 2) V] {a : I → V} {S : I → Finset V}

/-- Every pivot on any part has a neutral legal answer. -/
theorem accepts_of_neutral (e : I ≃ V) (b : I) (ha : ∀ i, i ≠ b → a i = e i)
    (hz : ∀ i, 0 ∈ S i) (l : ℕ) (hsize : 4*l + 4 ≤ Fintype.card V)
    (stable : ∀ T : Finset I, T.card ≤ l → target a ∈ space S (univ \ T))
    (pos : positiveThrough a S l) : accepts a S l := by
  exact neutral_game e b ha hz l hsize stable pos l (by simp)
    (by simp [legal]) (by simp [charge])

/-- Full surviving offset span supplies signed feasibility even after
nonneutral physical histories. -/
theorem signed_of_full (e : I ≃ V) (b : I) (ha : ∀ i, i ≠ b → a i = e i)
    (hz : ∀ i, 0 ∈ S i) (l : ℕ) (hsize : 4*l + 4 ≤ Fintype.card V)
    (full : ∀ T : Finset I, T.card ≤ l → space S (univ \ T) = ⊤) :
    ∀ k ≤ l, allSigned a S k := by
  intro k hk T ht y z hl
  apply signed_of_space e b ha hz hl (by omega)
  rw [full T (by omega)]
  trivial

end Primrose
