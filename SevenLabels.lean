module

public import OddVariant
public import SharpRank

@[expose] public section

/-! Section 8. Two missing labels at u=2, m=7. We use the same three
copies of label four with rows ordered 4,4,2,3,4,5,6. -/
namespace Primrose.SignedPart.Seven
open Finset Ten

abbrev G := ZMod 7
def C (x : G) : ℤ := ((x+1).val : ℤ)
def D (x : G) : ℤ := if x.val < 3 then (x.val:ℤ)+1 else (x.val:ℤ)-6
def base (x : G) : G := if x.val < 2 then 4 else x
def F (x : G) : ℤ := (base x).val-7
def bad (i j : G) := decide (F i + C j ≠ D (base i+j))
def cut (i j k : G) : Prop := bad i j ∧ k=base i+j
def S (_ : G) : Finset G := {0}
instance decidableCut (i j k : G) : Decidable (cut i j k) := by unfold cut; infer_instance

theorem cuts :
    (univ.filter fun p : G × G × G => cut p.1 p.2.1 p.2.2).card = 6 ∧
    Fintype.card G - (univ.image base).card = 2 ∧
    (∀ i : G, (univ.filter fun p : G × G => cut i p.1 p.2).card ≤ 2) ∧
    (∀ j : G, (univ.filter fun p : G × G => cut p.1 j p.2).card ≤ 2) ∧
    (∀ k : G, (univ.filter fun p : G × G => cut p.1 p.2 k).card ≤ 2) := by
  decide +kernel

theorem budget : Damage.budget cut 2 := by
  classical
  unfold Damage.budget
  have same (p : G × G → Prop) (D E : DecidablePred p) :
      (@Finset.filter _ p D univ).card = (@Finset.filter _ p E univ).card := by
    rw [Subsingleton.elim D E]
  refine ⟨fun i => ?_,fun j => ?_,fun k => ?_⟩
  · exact (same _ _ _).trans_le (cuts.2.2.1 i)
  · exact (same _ _ _).trans_le (cuts.2.2.2.1 j)
  · exact (same _ _ _).trans_le (cuts.2.2.2.2 k)

def y : G → G := ![0,2,1,5,3,4,6]
def z (i : G) : G := base i+y i

theorem physical :
    (∀ a b : G, y a = y b → a=b) ∧
    (∀ a b : G, z a = z b → a=b) ∧
    (∀ i : G, offset base i (y i) (z i) = 0 ∧ ¬ cut i (y i) (z i)) := by
  decide +kernel

theorem yes : unit base S cut := by
  obtain ⟨iy,iz,ok⟩ := physical
  let Y := Equiv.ofBijective y ((Fintype.bijective_iff_injective_and_card y).mpr
    ⟨fun _ _ => iy _ _,rfl⟩)
  let Z := Equiv.ofBijective z ((Fintype.bijective_iff_injective_and_card z).mpr
    ⟨fun _ _ => iz _ _,rfl⟩)
  apply signed_of_potentials
  intro W _ f g h H
  have sum (i : G) : f i + g (Y i) = h (Z i) := H _ _ _
    ⟨notMem_empty _,by simp,by simp,mem_singleton.mpr (ok i).1,(ok i).2⟩
  simp only [image_empty,sdiff_empty]
  rw [← Y.sum_comp g, ← Z.sum_comp h,← sum_add_distrib,sub_eq_zero]
  exact sum_congr rfl (fun i _ => sum i)

theorem signed_relation {i j k} (h : Slack.live base cut i j k) :
    F i+C j = D k := by
  rcases h with ⟨rfl, free⟩
  by_contra h
  exact free ⟨by simp [bad,h],rfl⟩

theorem rank_fails : ¬realRank base ∅ id id cut := by
  simp only [realRank,image_empty,sdiff_empty]
  refine Sharp.outside_span F C (fun k => - D k) ?_ (mem_univ 2)
    (mem_univ 0) (mem_univ 2) (by decide +kernel)
  intro i _ j _ k _ h
  rw [signed_relation h,add_neg_cancel]

end Primrose.SignedPart.Seven
