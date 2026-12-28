module

public import QuartetThree

@[expose] public section

namespace Primrose.Pruning.QuartetLift
open Finset
variable {V : Type} [AddCommGroup V] [DecidableEq V] [Fintype V]
variable {a b c d : V}

def cross (_a b _c d : V) : V → V → V → ℕ := fun x y _ => hit x (move y b d)

def fee (a b c d : V) : ℕ :=
  if a = d ∨ b = d then 0 else
    Fintype.card V * (Fintype.card V - if c = d ∨ a+b+c+d = 0 then 3 else 4)

omit [DecidableEq V] [Fintype V] in
lemma pair_fixed (h : Binary V) (x a b d : V) :
    PairOK a b x (move x d b) ↔ ¬ (a=d ∨ b=d) := by
  unfold PairOK
  rw [show move x d b + b = x + d from canc h _ _]
  simp only [Ne,mov_self h,add_right_inj]
  grind

omit [DecidableEq V] [Fintype V] in
lemma middle (h : Binary V) (x a b c d : V) :
    move x d b = move x a c ↔ a+b+c+d = 0 := by
  rw [move,move,add_assoc,add_assoc,add_right_inj,
    show a+b+c+d = (a+c)+(d+b) by ac_rfl]
  exact ⟨fun e => by rw [e,h],fun e => (eq_neg_of_add_eq_zero_right e).trans (neg_self h _)⟩

lemma exclusion (h : Binary V) (hs : Distinct a b c) (hd : ¬ (a=d ∨ b=d)) (x : V) :
    (thirds a b c x (move x d b)).card =
      Fintype.card V - if c=d ∨ a+b+c+d = 0 then 3 else 4 := by
  obtain ⟨had,hbd⟩ := not_or.mp hd
  obtain ⟨hab,hac,hbc⟩ := hs
  have hxy : x ≠ move x d b := mt (mov_self h _ _ _).mp (Ne.symm hbd)
  have hxz : x ≠ move x a c := mt (mov_self h _ _ _).mp hac
  have hyw : move x d b ≠ move x d c := fun e => hbc (add_left_cancel e)
  have hzw : move x a c ≠ move x d c := fun e => had (add_left_cancel (add_right_cancel e))
  have reduce : move (move x d b) b c = move x d c := by unfold move; rw [canc h]
  rw [thirds,reduce,card_univ_sdiff,insert_union,singleton_union]
  by_cases hc : c = d
  · have hx : move x d c = x := by rw [hc,move,canc h]
    have hyz : move x d b ≠ move x a c := by
      intro he
      rw [hc] at he
      have he' : x+b+d = x+a+d := by rw [add_right_comm x b d]; exact he
      exact hab (add_left_cancel (add_right_cancel he'.symm))
    rw [card_insert_of_mem (by simp [hx])]
    rw [ite_eq_left (Or.inl hc)]
    simp [hyz,hyw,hzw]
  · have hxw : x ≠ move x d c := mt (mov_self h _ _ _).mp (Ne.symm hc)
    rw [card_insert_of_notMem (by simp [hxy,hxz,hxw])]
    by_cases he : a+b+c+d = 0
    · rw [card_insert_of_mem (by simp [(middle h x a b c d).mpr he])]
      simp [he,hzw]
    · have hyz := mt (middle h x a b c d).mp he
      simp [hyz,hyw,hzw,hc,he]

open Classical in
lemma cross_fixed (h : Binary V) (a b c d x : V) :
    (∑ y, ∑ z, if TripleOK a b c x y z then cross a b c d x y z else 0) =
    if a=d ∨ b=d then 0 else (thirds a b c x (move x d b)).card := by
  classical
  rw [sum_eq_single (move x d b)]
  · simp only [cross,hit_reverse h x,TripleOK,pair_fixed h]
    simp only [hit,ite_true]
    by_cases hd : a=d ∨ b=d
    · simp [hd]
    · simp only [hd,not_false_eq_true,true_and,ite_false]
      rw [show (thirds a b c x (move x d b)).card = ∑ _ ∈ thirds a b c x (move x d b), (1:ℕ)
         by simp,show thirds a b c x (move x d b) =
         univ.filter (fun z => PairOK a c x z ∧ PairOK b c (move x d b) z) by
          ext z; rw [third_iff h,mem_filter]; simp,sum_filter]
  · intro y _ hy
    apply sum_eq_zero
    intro z _
    have e : cross a b c d x y z = 0 := by rw [cross,hit_reverse h]; simp [hit,hy]
    simp [e]
  · simp

theorem off_diagonal (h : Binary V) (hs : Distinct a b c) (d : V) :
    stat a b c (cross a b c d) = fee a b c d := by
  classical
  simp only [stat,triples,sum_filter,Fintype.sum_prod_type,cross_fixed h]
  unfold fee
  split
  next hd => simp
  next hd => simp only [exclusion h hs hd,sum_const,card_univ,smul_eq_mul]

end Primrose.Pruning.QuartetLift
