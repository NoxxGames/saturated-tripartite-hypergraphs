module

public import QuartetFour

@[expose] public section

namespace Primrose.Pruning.QuartetLift
open Finset Quartet

abbrev Word := Fin 6 → ZMod 2

def bits (n : ℕ) : Word := fun i => if n.testBit i.val then 1 else 0

lemma word_binary : Binary Word := by
  intro f
  funext i
  exact (show ∀ t : ZMod 2, t+t = 0 by decide) (f i)

lemma word_card : Fintype.card Word = 64 := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
  rfl

lemma xor_bits (a b : ℕ) : bits (a ^^^ b) = bits a + bits b := by
  funext i
  simp only [bits,Nat.testBit_xor,Pi.add_apply]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

lemma zero_bits : bits 0 = 0 := by funext i; simp [bits]

lemma same_bits {a b : ℕ} (ha : a < 2^6) (hb : b < 2^6) :
    bits a = bits b ↔ a = b := by
  refine ⟨fun h => Nat.eq_of_testBit_eq ?_,congrArg bits⟩
  intro i
  by_cases hi : i < 6
  · have he := congrFun h ⟨i,hi⟩
    simp only [bits] at he
    cases h₁ : a.testBit i <;> cases h₂ : b.testBit i <;> simp [h₁,h₂] at he ⊢
  · have ht := Nat.pow_le_pow_right (n:=2) (by decide) (le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (ha.trans_le ht),Nat.testBit_lt_two_pow (hb.trans_le ht)]

lemma value_lt {b s : ℕ} (hb : b < 2^6) (hs : s < 2^6) (i : ℕ) :
    value b s i < 2^6 := by
  unfold value
  apply Nat.xor_lt_two_pow hb
  split_ifs <;> first | decide | exact hs | exact Nat.xor_lt_two_pow hs (by decide)

theorem kind_lift {a b c d : ℕ} (ha : a < 2^6) (hb : b < 2^6) (hc : c < 2^6) (hd : d < 2^6)
    (hk : kind a b c d < 3) :
    (histories (bits a) (bits b) (bits c) (bits d)).card = fourCount 64 (kind a b c d) := by
  have hj : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    unfold kind at hk
    split at hk
    next => omega
    next he => simpa [and_assoc] using he
  have hs : Distinct (bits a) (bits b) (bits c) := by
    simpa only [Distinct,Ne,same_bits ha hb,same_bits ha hc,same_bits hb hc] using hj
  have hx := Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow ha hb) hc) hd
  have he : bits a + bits b + bits c + bits d = 0 ↔ a ^^^ b ^^^ c ^^^ d = 0 := by
    simpa only [xor_bits,zero_bits] using same_bits hx (show 0 < 2^6 by decide)
  rw [count_four word_binary hs (bits d) (by rw [word_card]; decide),word_card]
  congr 1
  simp [category,kind,he,same_bits ha hd,same_bits hb hd,same_bits hc hd,hj.1,hj.2.1,hj.2.2,
    or_assoc]

def Bounded (u v w : ℕ) := u < 2^6 ∧ v < 2^6 ∧ w < 2^6

noncomputable def physical (u v w : ℕ) (i j k l : Fin 4) :=
  (histories (bits (value 16 1 i)) (bits (value u 2 j)) (bits (value v 4 k))
    (bits (value w 8 l))).card

theorem physical_count {u v w : ℕ} (hb : Bounded u v w) (i j k l : Fin 4)
    (hk : classAt u v w i j k l < 3) :
    physical u v w i j k l = fourCount 64 (classAt u v w i j k l) := by
  rw [physical,reorder]
  exact kind_lift (value_lt (by decide) (by decide) _) (value_lt hb.2.1 (by decide) _)
    (value_lt hb.2.2 (by decide) _) (value_lt hb.1 (by decide) _) hk

theorem first_per_word (i j k l : Fin 4) : physical 6 9 47 i j k l = 13839104 := by
  rw [physical_count (by unfold Bounded; decide) i j k l (by rw [independent]; decide),
    independent]
  exact overlap_totals.2.1

theorem second_per_word (i j k l : Fin 4) :
    physical 1 2 3 i j k l = fourCount 64 (classAt 1 2 3 i j k l) :=
  physical_count (by unfold Bounded; decide) i j k l (distinct_prefix i j k l)



end Primrose.Pruning.QuartetLift
