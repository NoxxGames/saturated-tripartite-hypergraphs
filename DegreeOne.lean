module

public import UnitLaw
public import Hall

@[expose] public section

/-! Corollary 14. A surviving translate suffices in the matching case.
If every translate is hit, the selected bad cells themselves match, so a
nonzero translate of those cells survives. -/
namespace Primrose
open Finset Ten
namespace SignedPart
variable {I V : Type} [Fintype I] [Fintype V] [AddCommGroup V]
  {a : I → V} {S : I → Finset V} {R : I → V → V → Prop}

omit [AddCommGroup V] in
theorem row_unique (hu : Damage.budget R 1) {i : I} {x y b c : V}
    (h₁ : R i x y) (h₂ : R i b c) : x = b ∧ y = c := by
  classical
  have e : (x,y) = (b,c) :=
    card_le_one.mp (hu.1 i) _ (mem_filter.mpr ⟨mem_univ _,h₁⟩)
      _ (mem_filter.mpr ⟨mem_univ _,h₂⟩)
  exact Prod.mk.inj e

omit [AddCommGroup V] in
theorem col_unique (hu : Damage.budget R 1) {x : V} {i j : I} {y c : V}
    (h₁ : R i x y) (h₂ : R j x c) : i = j := by
  classical
  have e : (i,y) = (j,c) :=
    card_le_one.mp (hu.2.1 x) _ (mem_filter.mpr ⟨mem_univ _,h₁⟩)
      _ (mem_filter.mpr ⟨mem_univ _,h₂⟩)
  exact (Prod.mk.inj e).1

omit [AddCommGroup V] in
theorem sym_unique (hu : Damage.budget R 1) {y : V} {i j : I} {x b : V}
    (h₁ : R i x y) (h₂ : R j b y) : i = j := by
  classical
  have e : (i,x) = (j,b) :=
    card_le_one.mp (hu.2.2 y) _ (mem_filter.mpr ⟨mem_univ _,h₁⟩)
      _ (mem_filter.mpr ⟨mem_univ _,h₂⟩)
  exact (Prod.mk.inj e).1

variable [DecidableEq I] [DecidableEq V]

theorem matched_unit (ht : 2 ≤ Fintype.card V) (hu : Damage.budget R 1)
    (Y Z : I ≃ V) (h : ∀ i, member a S i (Y i) (Z i)) : unit a S R := by
  classical
  have valid : ∃ U W : I ≃ V, ∀ i, survives a S R i (U i) (W i) := by
    by_cases good : ∃ t : V, ∀ i, ¬R i (Y i+t) (Z i+t)
    · obtain ⟨t,clear⟩ := good
      refine ⟨Y.trans (Equiv.addRight t), Z.trans (Equiv.addRight t),fun i => ⟨?_,clear i⟩⟩
      change offset a i (Y i+t) (Z i+t) ∈ S i
      simpa only [member,offset,add_sub_add_right_eq_sub] using h i
    push Not at good
    choose ix bad using good
    have inj : Function.Injective ix := by
      intro x y eq
      have b := bad x
      rw [eq] at b
      exact add_left_cancel (row_unique hu b (bad y)).1
    let e : V ≃ I := Equiv.ofBijective ix
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,Fintype.card_congr Y.symm⟩)
    let col := fun i => Y i + e.symm i
    let sym := fun i => Z i + e.symm i
    have covered (i : I) : R i (col i) (sym i) := by
      have b := bad (e.symm i)
      rw [show ix (e.symm i) = i from e.apply_symm_apply _] at b
      exact b
    obtain ⟨t,_,hne⟩ := exists_mem_ne (show 1 < (univ : Finset V).card by rw [card_univ];omega)
      (0 : V)
    have ic : Function.Injective col := by
      intro i j eq
      have w := covered i
      rw [eq] at w
      exact col_unique hu w (covered j)
    have is : Function.Injective sym := by
      intro i j eq
      have w := covered i
      rw [eq] at w
      exact sym_unique hu w (covered j)
    let c := Equiv.ofBijective col
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨ic,Fintype.card_congr Y⟩)
    let s := Equiv.ofBijective sym
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨is,Fintype.card_congr Z⟩)
    refine ⟨c.trans (Equiv.addRight t),s.trans (Equiv.addRight t),fun i => ?_⟩
    change survives a S R i (col i + t) (sym i + t)
    constructor
    · simp only [member,offset,col,sym,add_sub_add_right_eq_sub]
      exact h i
    · intro h'
      have e' := (row_unique hu h' (covered i)).1
      exact hne (add_left_cancel (e'.trans (add_zero _).symm))
  obtain ⟨U,W,hv⟩ := valid
  apply signed_of_potentials
  intro G inst f g h H
  have bound (i : I) : f i + g (U i) = h (W i) :=
    H _ _ _ ⟨notMem_empty _,by simp,by simp,(hv i).1,(hv i).2⟩
  simp only [image_empty,sdiff_empty]
  rw [← U.sum_comp g, ← W.sum_comp h,← sum_add_distrib,sub_eq_zero]
  exact sum_congr rfl (fun i _ => bound i)

end SignedPart

open SignedPart
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
 [AddCommGroup V] {a : I → V} {S : I → Finset V} {R : I → V → V → Prop}

/-- Degree-one deletion, every finite additive abelian group of order at
least two, arbitrary physical row labels and no pins. -/
theorem corollary14 (card : Fintype.card I = Fintype.card V) (h0 : ∀ i, 0 ∈ S i)
    (hm : 2 ≤ Fintype.card V) (hu : Damage.budget R 1) :
    unit a S R ↔ target a ∈ generated S univ := by
  refine ⟨unit_necessary,fun hc => ?_⟩
  by_cases wide : ∃ i, 1 < (S i).card
  · obtain ⟨i,hi⟩ := wide
    exact (wide_row_unit (a:=a) card h0 hu.1 hi).mpr hc
  have hz : target a = 0 := by
    have trivial : generated S univ ≤ ⊥ := by
      apply (AddSubgroup.closure_le _).mpr
      rintro d ⟨i,_,hd⟩
      exact AddSubgroup.mem_bot.mpr (card_le_one.mp
        (show (S i).card ≤ 1 from le_of_not_gt (fun h => wide ⟨i,h⟩)) d hd 0 (h0 i))
    exact AddSubgroup.mem_bot.mp (trivial hc)
  obtain ⟨Y,Z,eq⟩ := Displacement.realise card a (fun _ => 0) (by simp [hz])
  exact matched_unit hm hu Y Z (fun i => by rw [member,eq];exact h0 _)

end Primrose
