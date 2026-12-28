module

public import OddPositive

@[expose] public section

namespace Primrose.SignedPart.Lift
open Pattern Ten Finset

variable {s : ℕ} [NeZero s]

def change3 (x : Board (ZMod 3) s) : ZMod s :=
  x.2 + if x = 0 then 3 else 0

theorem odd3 (hs : 5 ≤ s) (ho : Odd s) :
    let a := three.base (s:=s) change3
    let S : Board (ZMod 3) s → Finset (Board (ZMod 3) s) := three.lists
    let R := three.deleted (s:=s) change3
    Fintype.card (Board (ZMod 3) s) - (univ.image a).card = 1 ∧
    (∀ i, 0 ∈ S i) ∧ Damage.budget R s ∧ target a ∈ generated S univ ∧
    ¬ unit a S R ∧ Damage.positive a S ∅ (fun _=>0) (fun _=>0) R := by
  have hn : (3:ZMod s) ≠ 0 := by
    intro he
    have eq : (↑(3:ℕ):ZMod s) = 0 := by simpa using he
    have := Nat.le_of_dvd (by decide : 0<3) ((ZMod.natCast_eq_zero_iff 3 s).mp eq)
    omega
  have ht : (∑ j : Board (ZMod 3) s,change3 j) = 3 := by
    let p := ∑ j : ZMod s,j
    have h₀ : 2 • p = 0 := by rw [two_smul];exact two_sum_zero
    have tot : s • p = 0 := by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    have hp : p = 0 := by
      obtain ⟨k,e⟩ := ho
      have t : (2*k+1) • p = 0 := (congrArg (fun r : ℕ => r • p) e.symm).trans tot
      rwa [add_smul,Nat.mul_comm 2 k,mul_smul,h₀,smul_zero,one_smul,zero_add] at t
    have ht' : (∑ j : Board (ZMod 3) s,j.2) = 0 := by
      rw [Fintype.sum_prod_type]
      exact sum_eq_zero (fun _ _ => hp)
    simp only [change3,sum_add_distrib,ht',zero_add]
    simp
  refine ⟨?_,fun _ => mem_insert_self _ _,budget valid3 _,?_,bad_unit valid3 _
    (by rw [ht];exact hn),positive valid3 _⟩
  · let f := three.base (s:=s) change3
    have out (x : Board (ZMod 3) s) (h : x ≠ 0) : f x = x := by
      simp [f,base,three,change3,h]
    have eq : univ \ univ.image f = ({0} : Finset (Board (ZMod 3) s)) := by
      ext x
      rw [mem_sdiff,mem_singleton]
      constructor
      · intro h
        exact Classical.byContradiction (fun e => h.2 (mem_image.mpr ⟨x,mem_univ _,out x e⟩))
      · rintro rfl
        refine ⟨mem_univ _,?_⟩
        intro h
        obtain ⟨x,_,e⟩ := mem_image.mp h
        by_cases p : x=0
        · subst x
          have k : change3 (0 : Board (ZMod 3) s) = 0 := congrArg Prod.snd e
          exact hn (by simpa [change3] using k)
        · exact p ((out x p).symm.trans e)
    have n := congrArg card eq
    rwa [card_univ_sdiff,card_singleton] at n
  · rw [coarse_charge three _ (by decide +kernel),ht]
    have h := (generated (three.lists (s:=s)) univ).neg_mem
      ((generated (three.lists (s:=s)) univ).nsmul_mem three_generator 3)
    rw [Prod.smul_mk,show (3:ℕ) • (1:ZMod 3) = 0 by decide,
      nsmul_eq_mul,mul_one,Prod.neg_mk,neg_zero] at h
    simpa using h

end Primrose.SignedPart.Lift
namespace Primrose.SignedPart
open Finset Ten

/-- The order-one exception to the unit assertion. -/
theorem one_fails :
    let a : ZMod 1 → ZMod 1 := id
    let S : ZMod 1 → Finset (ZMod 1) := fun _ => {0}
    let R : ZMod 1 → ZMod 1 → ZMod 1 → Prop := fun _ _ _ => True
    Damage.budget R 1 ∧ target a ∈ generated S univ ∧ ¬unit a S R := by
  intro a S R
  refine ⟨?_,?_,?_⟩
  · classical
    have h (D : Finset (ZMod 1 × ZMod 1)) : D.card ≤ 1 := by
      simpa only [Fintype.card_prod,ZMod.card,one_mul] using card_le_univ D
    exact ⟨fun _ => h _,fun _ => h _,fun _ => h _⟩
  · rw [Subsingleton.elim (target a) 0]
    exact AddSubgroup.zero_mem _
  · rintro ⟨w,hw,hr,_,_⟩
    have hz : ∀ i j k, w i j k = 0 := fun i j k =>
      Classical.byContradiction fun h => (hw i j k h).2.2.2.2 trivial
    have x := hr 0
    simp [hz] at x

end Primrose.SignedPart
