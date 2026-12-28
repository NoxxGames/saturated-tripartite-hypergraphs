module

public import QuartetBase

@[expose] public section

namespace Primrose.Pruning.QuartetLift
open Finset Quartet
variable {V : Type} [AddCommGroup V] [DecidableEq V] [Fintype V]
variable {a b c d x y : V}

def seconds (a b x : V) := univ \ {x,move x a b}
def thirds (a b c x y : V) := univ \ ({x,y} ∪ {move x a c,move y b c})

lemma second_iff (h : Binary V) : y ∈ seconds a b x ↔ PairOK a b x y := by
  simp [seconds,acts h]

lemma third_iff (h : Binary V) {z : V} :
    z ∈ thirds a b c x y ↔ PairOK a c x z ∧ PairOK b c y z := by
  simp [thirds,acts h]
  tauto

omit [Fintype V] in
lemma hit_reverse (h : Binary V) (x y b c : V) :
    hit x (move y b c) = hit y (move x c b) := by
  have hh : x = move y b c ↔ y = move x c b := by
    rw [eq_comm,mov_eq h,eq_comm,← mov_eq h,eq_comm]
  simp only [hit,hh]

lemma third_card (h : Binary V) (hs : Distinct a b c) (p : PairOK a b x y) :
    (thirds a b c x y).card + 4 =
      Fintype.card V + (hit x (move y b c) + hit y (move x a c)) := by
  have hm : move x a c ≠ move y b c := fun e => p.2 (add_right_cancel e)
  have e := inclusion ({x,y} : Finset V) {move x a c,move y b c}
  have h₁ : hit x (move x a c) = 0 := by simp [hit,mov_self h,hs.2.1]
  have h₂ : hit y (move y b c) = 0 := by simp [hit,mov_self h,hs.2.2]
  simpa [thirds,p.1,hm,h₁,h₂] using e

lemma cross_card (h : Binary V) (hs : Distinct a b c) (x : V) :
    (∑ y ∈ seconds a b x, hit x (move y b c)) + (∑ y ∈ seconds a b x, hit y (move x a c)) = 2 := by
  have h₁ : move x c b ∈ seconds a b x := by
    have hne : move x c b ≠ x := Ne.symm (mt (mov_self h x c b).mp hs.2.2.symm)
    have hd : move x c b ≠ move x a b :=
      fun e => hs.2.1 (add_left_cancel (add_right_cancel e.symm))
    simp [seconds,hne,hd]
  have h₂ : move x a c ∈ seconds a b x := by
    have hne : move x a c ≠ x := Ne.symm (mt (mov_self h x a c).mp hs.2.1)
    have hd : move x a c ≠ move x a b := fun e => hs.2.2 (add_left_cancel e.symm)
    simp [seconds,hne,hd]
  simp only [hit_reverse h x]
  simp only [hit,sum_ite_eq',h₁,h₂,ite_true]

lemma fixed_first (h : Binary V) (hs : Distinct a b c) (x : V) :
    ∑ y ∈ seconds a b x, (thirds a b c x y).card =
      (Fintype.card V - 2)*(Fintype.card V - 4) + 2 := by
  have hc : (seconds a b x).card = Fintype.card V - 2 := by
    rw [seconds,card_univ_sdiff]
    simp [mov_self h,hs.1]
  have hm := room h hs
  have e := sum_congr (s₁:=seconds a b x) rfl
    (fun y hy => third_card h hs ((second_iff h).mp hy))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,hc,cross_card h hs x] at e
  have ha := Nat.mul_le_mul_left (Fintype.card V - 2) hm
  rw [Nat.mul_sub]
  omega

theorem count_three (h : Binary V) (hs : Distinct a b c) :
    (triples a b c).card = threeCount (Fintype.card V) := by
  classical
  have e : (triples a b c).card =
      ∑ x, ∑ y ∈ seconds a b x, (thirds a b c x y).card := by
    rw [show (triples a b c).card = ∑ _ ∈ triples a b c, (1:ℕ) by simp]
    simp only [triples,sum_filter,Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [show seconds a b x = univ.filter (PairOK a b x) by
      ext y; rw [second_iff h,mem_filter]; simp,sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases p : PairOK a b x y
    · rw [show (thirds a b c x y).card = ∑ _ ∈ thirds a b c x y, (1:ℕ) by simp,
        show thirds a b c x y = univ.filter (fun z => PairOK a c x z ∧ PairOK b c y z) by
          ext z; rw [third_iff h,mem_filter]; simp,sum_filter]
      simp [TripleOK,p]
    · simp [TripleOK,p]
  rw [e]
  simp only [fixed_first h hs,sum_const,card_univ,smul_eq_mul,threeCount]

end Primrose.Pruning.QuartetLift
