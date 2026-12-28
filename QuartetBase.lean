module

public import QuartetControl

@[expose] public section

/-! Fixed displacements. Each column x determines its symbol x+a. -/
namespace Primrose.Pruning.QuartetLift
open Finset
variable {V : Type} [AddCommGroup V] [DecidableEq V] [Fintype V]

abbrev Tri (V : Type) := V × V × V
abbrev Quad (V : Type) := V × V × V × V

def PairOK (a b x y : V) : Prop := x ≠ y ∧ x+a ≠ y+b
def TripleOK (a b c x y z : V) : Prop :=
  PairOK a b x y ∧ PairOK a c x z ∧ PairOK b c y z
def FourOK (a b c d x y z w : V) : Prop :=
  TripleOK a b c x y z ∧ PairOK a d x w ∧ PairOK b d y w ∧ PairOK c d z w

def Distinct (a b c : V) := a ≠ b ∧ a ≠ c ∧ b ≠ c
def Binary (V : Type) [AddCommGroup V] := ∀ x : V, x + x = 0

open Classical in
noncomputable def triples (a b c : V) :=
  univ.filter fun p : Tri V => TripleOK a b c p.1 p.2.1 p.2.2
open Classical in
noncomputable def histories (a b c d : V) :=
  univ.filter fun p : Quad V => FourOK a b c d p.1 p.2.1 p.2.2.1 p.2.2.2

noncomputable def stat (a b c : V) (f : V → V → V → ℕ) :=
  ∑ p ∈ triples a b c, f p.1 p.2.1 p.2.2

variable {a b c d x y z : V}

omit [DecidableEq V] [Fintype V] in
lemma flip : PairOK a b x y ↔ PairOK b a y x := by
  unfold PairOK
  exact and_congr ne_comm ne_comm

omit [DecidableEq V] [Fintype V] in
lemma canc (h : Binary V) (a b : V) : a+b+b = a := by rw [add_assoc,h,add_zero]

omit [DecidableEq V] [Fintype V] in
lemma neg_self (h : Binary V) (a : V) : -a = a := neg_eq_of_add_eq_zero_left (h a)

def move (x a d : V) := x+a+d

omit [DecidableEq V] [Fintype V] in
lemma mov_eq (h : Binary V) (x y a d : V) : move x a d = y ↔ x+a = y+d := by
  unfold move
  exact ⟨fun e => by rw [← e,canc h],fun e => by rw [e,canc h]⟩

omit [DecidableEq V] [Fintype V] in
lemma mov_self (h : Binary V) (x a d : V) : x = move x a d ↔ a = d := by
  rw [eq_comm,mov_eq h,add_right_inj]

omit [DecidableEq V] [Fintype V] in
lemma acts (h : Binary V) (x y a b : V) :
    PairOK a b x y ↔ y ≠ x ∧ y ≠ move x a b := by
  rw [PairOK,ne_comm,ne_comm (a:=y) (b:=move x a b),Ne,Ne,Ne,mov_eq h]

omit [DecidableEq V] in
lemma mem_tri (a b c : V) (p : Tri V) :
    p ∈ triples a b c ↔ TripleOK a b c p.1 p.2.1 p.2.2 := by simp [triples]

omit [DecidableEq V] in
lemma mem_hist (a b c d : V) (p : Quad V) :
    p ∈ histories a b c d ↔ FourOK a b c d p.1 p.2.1 p.2.2.1 p.2.2.2 := by simp [histories]

omit [DecidableEq V] in
lemma reorder (a b c d : V) :
    (histories a b c d).card = (histories a c d b).card := by
  refine card_bij' (fun p _ => (p.1,p.2.2.1,p.2.2.2,p.2.1))
    (fun p _ => (p.1,p.2.2.2,p.2.1,p.2.2.1)) ?_ ?_ (by intros; rfl) (by intros; rfl)
  · rintro ⟨x,y,z,w⟩ hp
    obtain ⟨⟨xy,xz,yz⟩,xw,yw,zw⟩ := (mem_hist ..).mp hp
    exact (mem_hist ..).mpr ⟨⟨xz,xw,zw⟩,xy,flip.mp yz,flip.mp yw⟩
  · rintro ⟨x,z,w,y⟩ hp
    obtain ⟨⟨xz,xw,zw⟩,xy,zy,wy⟩ := (mem_hist ..).mp hp
    exact (mem_hist ..).mpr ⟨⟨xy,xz,flip.mp zy⟩,xw,flip.mp wy,zw⟩

omit [DecidableEq V] in
lemma swapped (a b c : V) (f : V → V → V → ℕ) :
    stat a b c (fun x y z => f y x z) = stat b a c f := by
  refine sum_bij' (fun p _ => (p.2.1,p.1,p.2.2)) (fun p _ => (p.2.1,p.1,p.2.2))
    ?_ ?_ (by intros; rfl) (by intros; rfl) (by intros; rfl)
  all_goals
    intro p hp
    obtain ⟨xy,xz,yz⟩ := (mem_tri ..).mp hp
    exact (mem_tri ..).mpr ⟨flip.mp xy,yz,xz⟩

omit [DecidableEq V] in
lemma swapped' (a b c : V) (f : V → V → V → ℕ) :
    stat a b c (fun x y z => f x z y) = stat a c b f := by
  refine sum_bij' (fun p _ => (p.1,p.2.2,p.2.1)) (fun p _ => (p.1,p.2.2,p.2.1))
    ?_ ?_ (by intros; rfl) (by intros; rfl) (by intros; rfl)
  all_goals
    intro p hp
    obtain ⟨xy,xz,yz⟩ := (mem_tri ..).mp hp
    exact (mem_tri ..).mpr ⟨xz,xy,flip.mp yz⟩

def hit (x y : V) : ℕ := if x = y then 1 else 0

omit [AddCommGroup V] [Fintype V] in
lemma overlap {U W : Finset V} :
    (U ∩ W).card = ∑ x ∈ U, ∑ y ∈ W, hit x y := by
  have hs (x : V) : ∑ y ∈ W, hit x y = if x ∈ W then 1 else 0 := by simp [hit]
  simp only [hs,← sum_filter]
  simp [filter_mem_eq_inter]

omit [AddCommGroup V] in
lemma inclusion (U W : Finset V) :
    (univ \ (U ∪ W)).card + (U.card + W.card) =
    Fintype.card V + ∑ x ∈ U, ∑ y ∈ W, hit x y := by
  rw [← overlap,card_univ_sdiff]
  have h := card_union_add_card_inter U W
  have hi := card_le_univ (U ∪ W)
  omega

lemma room (h : Binary V) (habc : Distinct a b c) : 4 ≤ Fintype.card V := by
  obtain ⟨ab,ac,bc⟩ := habc
  have ha : a+b+c ≠ a := by
    intro he
    have t : b+c = 0 := by rw [add_assoc] at he; exact add_left_cancel (he.trans (add_zero a).symm)
    exact bc ((eq_neg_of_add_eq_zero_left t).trans (neg_self h _))
  have hb : a+b+c ≠ b := by
    intro he
    rw [add_comm a b,add_assoc] at he
    have t : a+c = 0 := add_left_cancel (he.trans (add_zero b).symm)
    exact ac ((eq_neg_of_add_eq_zero_left t).trans (neg_self h _))
  have hc : a+b+c ≠ c := by
    intro he
    have t : a+b = 0 := add_right_cancel (he.trans (zero_add c).symm)
    exact ab ((eq_neg_of_add_eq_zero_left t).trans (neg_self h _))
  simpa [ha,hb,hc,ab,ac,bc] using card_le_univ ({a+b+c,a,b,c} : Finset V)

end Primrose.Pruning.QuartetLift
