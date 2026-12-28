module

public import PowerSums

@[expose] public section

namespace Primrose.SignedPart.Lift
open Finset Ten Pattern

variable {s : ℕ} [NeZero s]

/-- Missing residues are exactly the entire coarse zero fibre. -/
theorem missing4 :
    Fintype.card (Board (ZMod 4) s) -
      ((univ : Finset (Board (ZMod 4) s)).image (four.base change4)).card = s := by
  let T := (univ : Finset (Board (ZMod 4) s)).image (four.base change4)
  have eq : univ \ T = (univ : Finset (ZMod s)).image (fun x => ((0,x) : Board (ZMod 4) s)) := by
    ext p
    rcases p with ⟨i,x⟩
    by_cases h : i = 0
    · subst i
      have n : ((0,x) : Board (ZMod 4) s) ∉ T := by
        intro he
        obtain ⟨j,_,hj⟩ := mem_image.mp he
        have hn : ∀ x : ZMod 4, b4 x ≠ 0 := by decide +kernel
        exact hn j.1 (congrArg Prod.fst hj)
      exact iff_of_true (mem_sdiff.mpr ⟨mem_univ _,n⟩)
        (mem_image.mpr ⟨x,mem_univ _,rfl⟩)
    · have hit : (i,x) ∈ T := by
        have ne : ((i,x) : Board (ZMod 4) s) ≠ 0 := fun e => h (congrArg Prod.fst e)
        exact mem_image.mpr ⟨(i,x),mem_univ _,by simp [four,base,b4,change4,h,ne]⟩
      exact iff_of_false (fun q => (mem_sdiff.mp q).2 hit)
        (by rintro q; obtain ⟨_,_,he⟩ := mem_image.mp q; exact h (congrArg Prod.fst he.symm))
  have n := congrArg card eq
  rw [card_univ_sdiff,card_image_of_injective _ (f := fun x : ZMod s => ((0,x) : Board (ZMod 4) s)) (fun _ _ e => congrArg Prod.snd e),
      card_univ,ZMod.card] at n
  exact n

theorem nodemand4 (hs : 5 ≤ s) :
    ¬ unit (four.base (s:=s) change4) four.lists (four.deleted change4) := by
  apply bad_unit valid4
  rw [four_total]
  have h : ((4:ℕ) : ZMod s) ≠ 0 :=
    fun e => by
      have := Nat.le_of_dvd (by decide : 0 < 4) ((ZMod.natCast_eq_zero_iff 4 s).mp e)
      omega
  exact_mod_cast h

theorem nodemand3 (hs : 2 ≤ s) (he : Even s) :
    ¬ unit (three.base (s:=s) Prod.snd) three.lists (three.deleted Prod.snd) := by
  apply bad_unit valid3
  rw [three_total he]
  intro h
  have h' := Nat.le_of_dvd (show 0 < s/2 by omega)
    ((ZMod.natCast_eq_zero_iff (s/2) s).mp h)
  omega

theorem budget_mono {I V : Type} [Fintype I] [Fintype V]
    {R : I → V → V → Prop} {n m : ℕ} (h : Damage.budget R n) (le : n ≤ m) :
    Damage.budget R m :=
  ⟨fun i => (h.1 i).trans le,fun j => (h.2.1 j).trans le,fun k => (h.2.2 k).trans le⟩

end Primrose.SignedPart.Lift

namespace Primrose
open Finset Ten SignedPart SignedPart.Lift SignedPart.Lift.Pattern

/-- Appendix D, the growing-label family. The parameter u is the allowed
maximum deletion degree. Already the two rectangles of degree u-1 suffice. -/
theorem growing_four (s : ℕ) [NeZero s] (hs : 5 ≤ s) :
    let G := Board (ZMod 4) s
    let a := four.base (s:=s) change4
    let S : G → Finset G := four.lists
    let R := four.deleted (s:=s) change4
    Fintype.card G = 4*(s+1)-4 ∧
    Fintype.card G - (univ.image a).card = s ∧
    (∀ i, 0 ∈ S i) ∧ Damage.budget R (s+1) ∧
    target a ∈ generated S univ ∧ ¬unit a S R ∧
    Damage.positive a S ∅ (fun _ => 0) (fun _ => 0) R := by
  refine ⟨?_,missing4,fun _ => mem_insert_self _ _,
    budget_mono (budget valid4 _) (Nat.le_succ _),four_charge,nodemand4 hs,positive valid4 _⟩
  simp only [Board,Fintype.card_prod,ZMod.card]
  omega

/-- Appendix D, the bijective family. Includes s=2, m=6, u=2. -/
theorem bijective_three (s : ℕ) [NeZero s] (hs : 2 ≤ s) (he : Even s) :
    let G := Board (ZMod 3) s
    let a := three.base (s:=s) Prod.snd
    let S : G → Finset G := three.lists
    let R := three.deleted (s:=s) Prod.snd
    Fintype.card G = 3*s ∧ Function.Bijective a ∧
    (∀ i, 0 ∈ S i) ∧ Damage.budget R s ∧
    target a ∈ generated S univ ∧ ¬unit a S R ∧
    Damage.positive a S ∅ (fun _ => 0) (fun _ => 0) R := by
  refine ⟨?_,Function.bijective_id,fun _ => mem_insert_self _ _,budget valid3 _,
    three_charge he,nodemand3 hs he,positive valid3 _⟩
  simp only [Board,Fintype.card_prod,ZMod.card]

end Primrose
