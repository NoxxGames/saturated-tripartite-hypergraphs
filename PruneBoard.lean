module

public import Theorem2

@[expose] public section

/-! Appendix C. Physical names for the residual vertices and retained edges.
The first summand of the odd row index is a duplicate (none) and is never
identified with its equal-baseline partner (some g) in the incidence matrix. -/
namespace Primrose.Pruning
open Finset

abbrev T (r : ℕ) := ZMod (2*r+1)
abbrev Label (r : ℕ) := ZMod 2 × T r
abbrev J (r : ℕ) := Option (T r)
abbrev I (r : ℕ) := Fin (r+1)
abbrev Reg (r : ℕ) := Fin (r-1)
abbrev Row (r : ℕ) := J r ⊕ Option (Reg r)
abbrev Side (r : ℕ) := I r ⊕ T r
abbrev Node (r : ℕ) := Row r ⊕ Side r ⊕ Side r
abbrev Triple (r : ℕ) := Row r × Side r × Side r

/-- The two odd-row blocks are indexed by the even endpoint. -/
abbrev Core (r : ℕ) := (J r × I r) ⊕ (J r × I r) ⊕ (Reg r × T r)
abbrev PairB (r : ℕ) := T r ⊕ T r
abbrev Edge (r : ℕ) := Core r ⊕ PairB r

variable {r : ℕ}

def ox (j : J r) : Row r := .inl j
def ex (i : Reg r) : Row r := .inr (some i)
def B (r : ℕ) : Row r := .inr none
def ev (i : I r) : Side r := .inl i
def od (y : T r) : Side r := .inr y
def X (x : Row r) : Node r := .inl x
def Y (y : Side r) : Node r := .inr (.inl y)
def Z (z : Side r) : Node r := .inr (.inr z)

def disp (g : T r) (j : J r) : T r := j.getD g
def win (i : I r) : T r := r + (i.val : T r)
def out (i : I r) : T r := win i + r
def step (i : Reg r) : T r := 2 * ((i.val : T r) + 1)

def core (g : T r) : Core r → Triple r
  | .inl (j,i) => (ox j, ev i, od (win i + disp g j))
  | .inr (.inl (j,i)) => (ox j, od (out i - disp g j), ev i)
  | .inr (.inr (i,y)) => (ex i, od y, od (y + step i))

def face : PairB r → Triple r
  | .inl y => (B r, od y, od y)
  | .inr y => (B r, od y, od (y-1))

def edge (g : T r) : Edge r → Triple r := Sum.elim (core g) face

lemma two_r (r : ℕ) : (2 : T r) * r = -1 := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using ZMod.natCast_self (2*r+1)

lemma one_ne (hr : 0 < r) : (1 : T r) ≠ 0 := by
  have : Fact (1 < 2*r+1) := ⟨by omega⟩
  exact one_ne_zero

lemma win_inj : Function.Injective (win (r := r)) := by
  intro i j hij
  have h := congrArg ZMod.val (add_left_cancel hij : (i.val : T r) = j.val)
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at h
  exact Fin.ext h

lemma out_inj : Function.Injective (out (r := r)) :=
  fun _ _ h => win_inj (add_right_cancel h)

lemma out_eq (i : I r) : out i = (i.val : T r) - 1 := by
  unfold out win
  rw [show (r:T r) + i.val + r = i.val + 2*(r:T r) by ring,two_r,sub_eq_add_neg]

lemma face_inj (hr : 0 < r) : Function.Injective (face (r := r)) := by
  rintro (a|a) (b|b) <;> simp [face,od] <;> grind [one_ne]

lemma edge_inj (hr : 0 < r) (g : T r) : Function.Injective (edge g) := by
  rintro (h|a) (k|b)
  · rcases h with ⟨j,i⟩ | (⟨j,i⟩ | ⟨j,i⟩) <;>
      rcases k with ⟨l,m⟩ | (⟨l,m⟩ | ⟨l,m⟩) <;>
      simp [edge,core,ox,ex,ev,od] <;> grind
  · rcases h with ⟨j,i⟩ | (⟨j,i⟩ | ⟨j,i⟩) <;> cases b <;>
      simp [edge,core,face,B,ox,ex]
  · rcases k with ⟨j,i⟩ | (⟨j,i⟩ | ⟨j,i⟩) <;> cases a <;>
      simp [edge,core,face,B,ox,ex]
  · exact fun h => congrArg Sum.inr (face_inj hr h)

lemma card_row (hr : 0 < r) : Fintype.card (Row r) = 3*r+2 := by
  simp [Row,J,T,Reg,ZMod.card]
  omega

lemma card_side (r : ℕ) : Fintype.card (Side r) = 3*r+2 := by
  simp [Side,I,T,ZMod.card]
  omega

lemma card_edge (hr : 0 < r) : Fintype.card (Edge r) = (r+1)*(6*r+5) := by
  simp [Edge,Core,PairB,J,I,T,Reg,ZMod.card]
  have h : (r-1)*(2*r+1) + (2*r+1) = r*(2*r+1) := by
    rw [← Nat.succ_mul, show (r-1).succ = r by omega]
  nlinarith

lemma card_B (r : ℕ) : Fintype.card (PairB r) = 4*r+2 := by
  simp [PairB,T,ZMod.card]
  omega

end Primrose.Pruning
