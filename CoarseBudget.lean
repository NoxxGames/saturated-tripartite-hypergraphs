module

public import CoarsePattern

@[expose] public section

/-! Count deleted triples by physical coordinate. -/
namespace Primrose.SignedPart.Lift.Pattern
open Finset Ten
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {s : ℕ} [NeZero s]
  {P : Pattern A}

private theorem count_by {X : Type} (C : Finset X) (f : X → ZMod s)
    (h : ∀ x ∈ C, ∀ y ∈ C, f x = f y → x=y) : C.card ≤ s := by
  have he := card_le_univ (C.image f)
  have hin : Set.InjOn f ↑C := fun x hx y hy => h x hx y hy
  rwa [card_image_of_injOn hin,ZMod.card] at he

omit [DecidableEq A] in
theorem budget (ok : P.Valid) (κ : Board A s → ZMod s) :
    Damage.budget (P.deleted κ) s := by
  classical
  unfold Damage.budget
  refine ⟨fun i => ?_,fun j => ?_,fun k => ?_⟩
  · apply count_by _ (fun q => q.1.2)
    rintro ⟨j,k⟩ h ⟨v,w⟩ h' e
    obtain ⟨f,he⟩ := (mem_filter.mp h).2
    obtain ⟨f',he'⟩ := (mem_filter.mp h').2
    have ju : j=v := Prod.ext (ok.row _ _ _ f f') e
    exact Prod.ext ju (he.trans ((congrArg (fun t => t + P.base κ i) ju).trans he'.symm))
  · apply count_by _ (fun q => q.1.2)
    rintro ⟨i,k⟩ h ⟨v,w⟩ h' e
    obtain ⟨f,he⟩ := (mem_filter.mp h).2
    obtain ⟨f',he'⟩ := (mem_filter.mp h').2
    have iv : i=v := Prod.ext (ok.col _ _ _ f f') e
    exact Prod.ext iv (he.trans ((congrArg (fun t => j + P.base κ t) iv).trans he'.symm))
  · apply count_by _ (fun q => q.1.2)
    rintro ⟨i,j⟩ h ⟨v,w⟩ h' e
    obtain ⟨f,he⟩ := (mem_filter.mp h).2
    obtain ⟨f',he'⟩ := (mem_filter.mp h').2
    have heq : j + P.base κ i = w + P.base κ v := he.symm.trans he'
    have iv : i=v := Prod.ext (ok.sym _ _ _ _ f f' (congrArg Prod.fst heq)) e
    rw [iv] at heq
    exact Prod.ext iv (add_right_cancel heq)

omit [DecidableEq A] [AddCommGroup A] in
theorem sum_fibre (κ : Board A s → ZMod s) (B : A → ℤ) :
    (∑ x : Board A s, (κ x - (B x.1 : ZMod s))) = ∑ x, κ x := by
  rw [sum_sub_distrib]
  have hb : ∑ x : Board A s, (B x.1 : ZMod s) = 0 := by
    rw [Fintype.sum_prod_type]
    exact sum_eq_zero fun i _ => by dsimp only; rw [sum_const, card_univ]; exact card_nsmul_eq_zero
  rw [hb,sub_zero]

theorem bad_unit (ok : P.Valid) (κ : Board A s → ZMod s)
    (bad : ∑ x, κ x ≠ 0) : ¬ unit (P.base κ) P.lists (P.deleted κ) := by
  apply obstruction _ _ _ (dual ok κ)
  rw [sum_fibre κ P.F, sum_fibre Prod.snd P.C, sum_fibre Prod.snd P.D,add_sub_cancel_right]
  exact bad

end Primrose.SignedPart.Lift.Pattern
