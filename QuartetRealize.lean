module

public import QuartetLabels

@[expose] public section

namespace Primrose.Pruning.QuartetLift
open Finset Strategic Quartet

variable {V : Type} [AddCommGroup V] [Fintype V]

def vec (a b c d : V) : Fin 4 → V := ![a,b,c,d]

omit [AddCommGroup V] [Fintype V] in
lemma vec_inj (x y z w : V) : Function.Injective (vec x y z w) ↔
    x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w := by
  simp [vec,Function.Injective,Fin.forall_fin_succ]
  grind

omit [AddCommGroup V] [Fintype V] in
lemma eta_vec (f : Fin 4 → V) : vec (f 0) (f 1) (f 2) (f 3) = f := by
  apply funext
  simp [Fin.forall_fin_succ,vec]

omit [Fintype V] in
lemma both_inj (a b c d x y z w : V) : FourOK a b c d x y z w ↔
    Function.Injective (vec x y z w) ∧
    Function.Injective (vec (x+a) (y+b) (z+c) (w+d)) := by
  rw [vec_inj,vec_inj]
  unfold FourOK TripleOK PairOK
  tauto

omit [Fintype V] in
lemma symbol_vec (a b c d x y z w : V) :
    vec (x+a) (y+b) (z+c) (w+d) = vec x y z w + vec a b c d := by
  apply funext
  simp [vec,Fin.forall_fin_succ]

/-- Bijection to the pre-existing physical realization predicate, retaining
the manuscript order. In particular a choice of columns counts exactly once. -/
noncomputable def toRealization (a b c d : V) :
    ↥(histories a b c d) ≃ {p // realization (vec a b c d) p} where
  toFun p := by
    let x := vec p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2
    have h := (both_inj ..).mp ((mem_hist ..).mp p.property)
    rw [symbol_vec] at h
    exact ⟨(x,x+vec a b c d),h.1,h.2,fun i => add_sub_cancel_left ..⟩
  invFun p := by
    let x := p.val.1
    refine ⟨(x 0,x 1,x 2,x 3),(mem_hist ..).mpr ((both_inj ..).mpr ?_)⟩
    have he : p.val.2 = x + vec a b c d := by
      funext i
      exact (sub_eq_iff_eq_add'.mp (p.property.2.2 i))
    change Function.Injective (vec (x 0) (x 1) (x 2) (x 3)) ∧
      Function.Injective (vec (x 0+a) (x 1+b) (x 2+c) (x 3+d))
    rw [symbol_vec,eta_vec,← he]
    exact ⟨p.property.1,p.property.2.1⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact eta_vec p.val.1
    · change vec (p.val.1 0) (p.val.1 1) (p.val.1 2) (p.val.1 3) + vec a b c d = p.val.2
      rw [eta_vec]
      funext i
      exact (sub_eq_iff_eq_add'.mp (p.property.2.2 i)).symm

theorem realization_card (a b c d : V) :
    Nat.card {p // realization (vec a b c d) p} = (histories a b c d).card := by
  rw [Nat.card_congr (toRealization a b c d).symm,Nat.card_eq_fintype_card,Fintype.card_coe]

def actual (u v w : ℕ) (i j k l : Fin 4) : Fin 4 → Word :=
  vec (bits (value 16 1 i)) (bits (value u 2 j)) (bits (value v 4 k)) (bits (value w 8 l))

theorem physical_realization (u v w : ℕ) (i j k l : Fin 4) :
    Nat.card {p // realization (actual u v w i j k l) p} = physical u v w i j k l :=
  realization_card ..


end Primrose.Pruning.QuartetLift
