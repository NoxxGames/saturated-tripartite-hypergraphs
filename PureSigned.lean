module

public import PureRigidity

@[expose] public section

/-! Section 8. Pure physical deletions at the integral threshold. -/

namespace Primrose
open Finset Ten

namespace SignedPart
open Primrose.SignedPart.Pure

variable {I V W : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V] [AddCommGroup W]
variable {a : I → V} {S : I → Finset V} {R : I → V → V → Prop} {u : ℕ}

/-- Apply the increment theorem to any representatives of the actual labels. -/
theorem regular_pure (card : Fintype.card I = Fintype.card V)
    (h0 : ∀ i, 0 ∈ S i) (hu : Damage.budget R u)
    (hmin : 2 ≤ u) (hm : 4*u-1 ≤ Fintype.card V)
    (few : Fintype.card V - (univ.image a).card ≤ u-1) :
    Regular a S ∅ (fun _ => 0) (fun _ => 0) R := by
  classical
  let A := univ \ univ.image a
  have thr : Threshold A u := ⟨by rwa [show A = _ from rfl,card_univ_sdiff],hmin,hm⟩
  have : Nonempty I := Fintype.card_pos_iff.mp (card ▸ Fintype.card_pos (α := V))
  let i := Function.invFun a
  have rep (x : V) (hx : x ∉ A) : a (i x) = x := by
    apply Function.invFun_eq
    by_contra h
    apply hx
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rintro h'
    obtain ⟨j,_,hj⟩ := mem_image.mp h'
    exact h ⟨j,hj⟩
  intro W inst f g h eqn
  have agree : Agrees A ∅ ∅ (fun x b => ¬R (i x) b (x+b)) (fun x => f (i x)) g h := by
    intro x hx b _ _ mask
    exact eqn _ _ _ ⟨notMem_empty _,by simp,by simp,by simpa [offset,rep x hx] using h0 (i x),mask⟩
  have ctl := control_of_agrees (thin_mask hu i) agree
  let D : V →+ W := AddMonoidHom.mk' (fun y => g y - g 0) (by
    intro v w
    have hh := ctl.flat_all thr w v 0
    rw [step,step,zero_add] at hh
    calc
      g (v+w) - g 0 = g v - g 0 + (g (v+w) - g v) := by abel
      _ = _ := by rw [hh])
  have cg (y : V) : g y = g 0 + D y := by
    change g y = g 0 + (g y - g 0)
    abel
  have ch (z : V) : h z = (h 0 - g 0) + g 0 + D z := by
    have he : h z - h 0 = D z := by
      have h' := ctl.uniform thr (ctl.flat_all thr z) 0 0
      rw [step,step,zero_add] at h'
      exact h'
    rw [← he];abel
  obtain ⟨hf,hk⟩ := recover_rows hu (by rw [card_empty];omega) h0 eqn
    (p:=h 0 - g 0) (q:=g 0) (D:=D) (fun y _ => cg y) (fun z _ => ch z)
  exact ⟨D,h 0 - g 0,g 0,hf,fun y _ => cg y,fun z _ => ch z,hk⟩

abbrev whole (a : I → V) (S : I → Finset V) (R : I → V → V → Prop) :=
  Presentation ∅ (fun _ => 0) (fun _ => 0) (Live a S ∅ (fun _ => 0) (fun _ => 0) R)

abbrev unit (a : I → V) (S : I → Finset V) (R : I → V → V → Prop) : Prop :=
  Damage.signed a S ∅ (fun _ => 0) (fun _ => 0) R

/-- Necessity needs no size, incidence, or normalization promise. -/
theorem unit_necessary (hs : unit a S R) : target a ∈ generated S univ := by
  obtain ⟨w,hw,hc⟩ := hs
  have h : Ten.signed a S ∅ (fun _ => 0) (fun _ => 0) := by
    refine ⟨w,?_,hc⟩
    intro i b c hn
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hw i b c hn
    exact ⟨h₁,h₂,h₃,h₄⟩
  simpa using signed_charge (by simp [legal]) h

end SignedPart

open SignedPart
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V] {a : I → V} {S : I → Finset V} {R : I → V → V → Prop} {u : ℕ}

/-- Theorem 13. Both oriented integer presentations and the exact charged
unit-demand test. Repetitions of baseline labels are allowed. -/
theorem theorem13 (card : Fintype.card I = Fintype.card V)
    (h0 : ∀ i, 0 ∈ S i) (hu : Damage.budget R u)
    (hmin : 2 ≤ u) (hm : 4*u-1 ≤ Fintype.card V)
    (few : Fintype.card V - (univ.image a).card ≤ u-1) :
    Nonempty (whole a (fun _ => {0}) R ≃+ ℤ × ℤ × V) ∧
    Nonempty (whole a S R ≃+ ℤ × ℤ × (V ⧸ generated S univ)) ∧
    (unit a S R ↔ target a ∈ generated S univ) := by
  have reg : Regular a S ∅ (fun _ => 0) (fun _ => 0) R := regular_pure card h0 hu hmin hm few
  have reg₀ : Regular a (fun _ => {0}) ∅ (fun _ => 0) (fun _ => 0) R := regular_pure card (S := fun _ => {0}) (fun _ => mem_singleton_self _) hu hmin hm few
  have lt : 2*(∅ : Finset I).card < Fintype.card V := by rw [card_empty];omega
  refine ⟨presentation_neutral reg₀ card lt,?_,?_⟩
  · obtain ⟨b⟩ := presentation reg card lt
    have eq : generated S (univ \ (∅ : Finset I)) = generated S univ := by rw [sdiff_empty]
    exact ⟨b.trans (AddEquiv.prodCongr (AddEquiv.refl _)
      (AddEquiv.prodCongr (AddEquiv.refl _) (QuotientAddGroup.quotientAddEquivOfEq eq)))⟩
  · simpa using regular_signed card (by simp [legal]) reg

end Primrose
