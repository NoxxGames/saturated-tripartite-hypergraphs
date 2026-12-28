module

public import Reflection

@[expose] public section

/-! The pure-deletion rigidity endpoint. Prove that doubling on the
quotient by the constant shifts is bijective, then bound the size of that
subgroup from both sides. -/
namespace Primrose.SignedPart.Pure
open Finset

variable {V W : Type} [Fintype V] [AddCommGroup V] [AddCommGroup W]
variable {A : Finset V} {f g h : V → W} {u : ℕ} {t x y : V}

namespace Control
variable (C : Control A f g h u) (H : Threshold A u)
include C H

theorem has_bad (n : ¬ flat g t) (_hx : x ∉ A) (ht : x+t ∉ A) :
    ∃ y, ¬ ok f g h x y := by
  by_contra! good
  apply n
  have hm := H.size
  have hs := H.start
  exact flat_of_near (m:=u) (w:=step f t x) (by omega) C H
    ((C.row _ ht).mono (fun w e => horizontal t e (good (w+t))))

theorem bad_pair (n : ¬ flat g t) (v : V) :
    ∃ x y y', x ∉ A ∧ x+v ∉ A ∧ ¬ ok f g h x y ∧ ¬ ok f g h (x+v) y' := by
  have hm := H.size
  have he := H.few
  have hs := H.start
  have good := (Most.outside A).both ((Most.outside A).via (Equiv.addRight t))
  obtain ⟨x,⟨hx,hxt⟩,hxv,hxvt⟩ := (good.both (good.via (Equiv.addRight v))).pick (by omega)
  obtain ⟨y,bad⟩ := C.has_bad H n hx hxt
  obtain ⟨y',bad'⟩ := C.has_bad H n (x:=x+v) hxv hxvt
  exact ⟨x,y,y',hx,hxv,bad,bad'⟩

theorem double_inj (n : ¬ flat g t) :
    Function.Injective (fun x : V ⧸ constants g => x+x) := by
  apply Finite.injective_iff_surjective.mpr
  let π := QuotientAddGroup.mk' (constants g)
  intro q
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (constants g) q
  obtain ⟨x,y,y',hx,hxv,bad,bad'⟩ := C.bad_pair H n v
  have h := C.bad_key H hx hxv bad bad'
  have eq : π ((x+y+y)-(x+v+y'+y')) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr h
  refine ⟨π (y-y'),?_⟩
  change π (y-y') + π (y-y') = π v
  rw [← map_add,← sub_eq_zero,← map_sub,
      show (y-y')+(y-y')-v = (x+y+y)-(x+v+y'+y') by abel,eq]

theorem all_bad (_hx : x ∉ A) (bad : ¬ok f g h x y) (s : constants g) :
    ¬ok f g h x (y+s.val) := by
  intro e
  apply bad
  have U := C.uniform H (flat_iff.mp s.property) (x+y) y
  unfold step at U
  unfold ok at e ⊢
  rw [← add_assoc] at e
  rw [← e] at U
  have E : h (x+y) = f x + g (y+s.val) - (g (y+s.val)-g y) := by rw [← U,sub_sub_cancel]
  rw [E];abel

theorem upper (hx : x ∉ A) (bad : ¬ok f g h x y) : Nat.card (constants g) ≤ u := by
  classical
  let F : constants g → V := fun s => y+s.val
  have hf : Function.Injective F := fun _ _ he => Subtype.ext (add_left_cancel he)
  have c := (C.row x hx).count (univ.image F) (by
    intro z hz
    obtain ⟨s,_,rfl⟩ := mem_image.mp hz
    exact C.all_bad H hx bad s)
  rwa [card_image_of_injective _ hf,card_univ,← Nat.card_eq_fintype_card] at c

theorem row_sharp (n : ¬flat g t) (hx : x ∉ A) :
    Most (Nat.card (constants g)) (ok f g h x) := by
  classical
  by_cases b : ∃ z, ¬ok f g h x z
  · obtain ⟨z,bz⟩ := b
    let F : constants g → V := fun s => z+s.val
    refine ⟨univ.image F, ?_, ?_⟩
    · rw [Nat.card_eq_fintype_card]
      exact card_image_le.trans_eq card_univ
    intro y hy
    by_contra bad
    have h := C.bad_key H hx hx bad bz
    have eq : (y-z)+(y-z) ∈ constants g := by
      rw [show y-z+(y-z) = (x+y+y)-(x+z+z) by abel]
      exact h
    let π := QuotientAddGroup.mk' (constants g)
    have e : π ((y-z)+(y-z)) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr eq
    have e' : π (y-z) = 0 := by
      apply C.double_inj H n
      change π (y-z) + π (y-z) = 0+0
      rw [← map_add,e,add_zero]
    have e'' : y-z ∈ constants g := (QuotientAddGroup.eq_zero_iff _).mp e'
    exact hy (mem_image.mpr ⟨⟨y-z,e''⟩,mem_univ _,show z+(y-z)=y by abel⟩)
  · exact Most.all (fun x => Classical.byContradiction fun hn => b ⟨x,hn⟩)

theorem flat_all (t : V) : flat g t := by
  classical
  by_contra n
  have hm := H.size
  have hs := H.start
  have he := H.few
  obtain ⟨x,hx,hxt⟩ :=
    ((Most.outside A).both ((Most.outside A).via (Equiv.addRight t))).pick (by omega)
  obtain ⟨y,bad⟩ := C.has_bad H n hx hxt
  have upper' := C.upper H hx bad
  have cost : Fintype.card V ≤ Nat.card (constants g) + Nat.card (constants g) + (u+u) := by
    by_contra! small
    apply n
    exact flat_of_near small C H (w:=step f t x)
      (((C.row_sharp H n hxt).both ((C.row_sharp H n hx).via (Equiv.addRight t))).mono
        (fun _ h => horizontal t h.1 h.2))
  have s : Nat.card (constants g) = u := by omega
  have eq := (constants g).card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_eq_fintype_card (α:=V),s] at eq
  have four : Nat.card (V ⧸ constants g) = 4 := by
    have ht : 3*u < Fintype.card V := by omega
    have lb : 3 < Nat.card (V ⧸ constants g) := by
      by_contra! h
      have a := Nat.mul_le_mul_right u h
      omega
    have ub : Nat.card (V ⧸ constants g) ≤ 4 := by
      by_contra! h
      have a := Nat.mul_le_mul_right u (show 5 ≤ Nat.card (V ⧸ constants g) by omega)
      omega
    omega
  let : Fintype (V ⧸ constants g) := Fintype.ofFinite _
  have power (b : V ⧸ constants g) : b+b+(b+b) = 0 := by
    have h : Fintype.card (V ⧸ constants g) • b = 0 := card_nsmul_eq_zero
    rw [← Nat.card_eq_fintype_card, four,show 4=2*2 by rfl, mul_smul,two_smul,two_smul] at h
    exact h
  let p := QuotientAddGroup.mk' (constants g)
  have pt : p t = 0 := by
    have h := C.double_inj H n
    apply h
    change p t + p t = 0+0
    apply h
    change p t + p t + (p t+p t) = 0+0+(0+0)
    rw [power];simp
  exact n (flat_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp pt))

end Control
end Primrose.SignedPart.Pure
