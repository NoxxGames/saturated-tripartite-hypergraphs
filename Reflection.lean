module

public import PureShift

@[expose] public section

namespace Primrose.SignedPart.Pure
open Finset

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  {f g h : V → W} {A : Finset V} {u : ℕ} {x y z s t : V}

def constants (g : V → W) : AddSubgroup V where
  carrier := {t | flat g t}
  zero_mem' := by intro x y; simp [step]
  add_mem' := by
    intro a b ha hb x y
    have ah : step g a x = step g a y := ha x y
    have bh : step g b (x+a) = step g b (y+a) := hb _ _
    calc
      _ = step g b (x+a) + step g a x := by unfold step; rw [← add_assoc]; abel
      _ = _ := by rw [ah,bh];unfold step;rw [← add_assoc];abel
  neg_mem' := by
    intro a ha x y
    have H : step g a (x + -a) = step g a (y + -a) := ha _ _
    simpa [step] using congrArg Neg.neg H

omit [AddCommGroup V] in
theorem restore_once {p : V → Prop} {n : ℕ} {a : V}
    (hp : Most n p) (hbad : ¬p a) :
    Most (n-1) (fun x => p x ∨ x = a) := by
  classical
  obtain ⟨E,hE,good⟩ := hp
  have ha : a ∈ E := Classical.byContradiction (fun h => hbad (good a h))
  refine ⟨E.erase a,by rw [card_erase_of_mem ha];omega,?_⟩
  intro x hx
  by_cases he : x = a
  · exact Or.inr he
  · exact Or.inl (good _ (fun hin => hx (mem_erase.mpr ⟨he,hin⟩)))

theorem flat_iff : t ∈ constants g ↔ flat g t := Iff.rfl

theorem flat_of_near [Fintype V] {m : ℕ} {w : W}
    (size : m+(u+u) < Fintype.card V) (c : Control A f g h u)
    (r : Threshold A u) (a : Most m (fun x => step g t x = w)) :
    flat g t := by
  intro x y
  have h₁ := Most.agree a (c.gOccurs r x t) size
  have h₂ := Most.agree a (c.gOccurs r y t) size
  exact h₁.symm.trans h₂

namespace Control
variable [Fintype V] (c : Control A f g h u) (r : Threshold A u)
include c r

theorem uniform (hflat : flat g t) (z y : V) : step h t z = step g t y := by
  obtain ⟨v,he⟩ := (c.hOccurs r z t).pick (by have hm := r.size; have h₂ := r.start;omega)
  exact he.symm.trans (hflat v y)

/-- Both failures at a common argument save one exceptional input when
comparing the two row tests. A nonconstant increment forbids this. -/
theorem nonequal (n : ¬flat g t) (hx : x ∉ A) (hxt : x+t ∉ A) (bad : ¬ok f g h x y) :
    step h t (x+y) ≠ step f t x ∧ step g t (y-t) ≠ step f t x := by
  have hm := r.size
  have h₂ := r.start
  constructor
  · intro equal
    have bad' : ¬ok f g h (x+t) y := by
      intro hp
      apply bad
      unfold step at equal
      unfold ok at hp ⊢
      rw [show x+y+t=x+t+y by abel,← hp] at equal
      have he : h (x+y) = f (x+t) + g y - (f (x+t) - f x) :=
        by rw [← equal, sub_sub_cancel]
      rw [he];abel
    have better := (c.row _ hxt).overlap (c.row _ hx) bad' bad
    have occH := (restore_once better (a := y) (fun e => bad e.2)).mono
      (Q := fun v => step h t (x+v) = step f t x) (by
        intro v hv
        rcases hv with e|rfl
        · exact vertical t e.1 e.2
        · exact equal)
    obtain ⟨i,j,hneq⟩ := show ∃ i j, step g t i ≠ step g t j from by
      by_contra! h
      exact n h
    have forced (v : V) : step f t x = step g t v := by
      obtain ⟨l,hl,ht,eq⟩ := c.gReal r v t
      have hfreq := (c.hCommon hl ht).via (Equiv.addLeft x)
      exact (Most.agree occH hfreq (by omega)).trans eq.symm
    exact hneq ((forced i).symm.trans (forced j))
  · intro equal
    have bad' : ¬ok f g h (x+t) (y-t) := by
      intro hp
      apply bad
      unfold step at equal
      unfold ok at hp ⊢
      rw [show x+t+(y-t)=x+y by abel] at hp
      rw [sub_add_cancel] at equal
      rw [← hp]
      calc
        f x + g y = f x + (g y - g (y-t)) + g (y-t) := by abel
        _ = _ := by rw [equal];abel
    have bad'' : ¬ok f g h x ((Equiv.addRight t) (y-t)) := by
      change ¬ok _ _ _ _ (y-t+t)
      rwa [sub_add_cancel]
    have better := (c.row _ hxt).overlap ((c.row _ hx).via (Equiv.addRight t)) bad' bad''
    apply n
    exact flat_of_near (w := step f t x) (m:=u+u-1-1) (by omega) c r
      ((restore_once better (a:=y-t) (fun e => bad' e.1)).mono (by
        intro v hv
        rcases hv with e|rfl
        · exact horizontal t e.1 e.2
        · exact equal))

/-- Reflection identity in the group of potential values. -/
theorem reflect (hx : x ∉ A) (hxt : x+t ∉ A) (bad : ¬ok f g h x y) :
    h (x+y+t) + g (y-t) = h (x+y) + g y := by
  have eq : step h t (x+y) = step g t (y-t) := by
    by_cases n : flat g t
    · exact c.uniform r n _ _
    have ⟨b₁,b₂⟩ := c.nonequal r n hx hxt bad
    have h₂ := r.start
    have hm := r.size
    exact Most.at_most_two (c.gCommon hx hxt) (c.hOccurs r (x+y) t)
      (c.gOccurs r (y-t) t) (by omega) b₁ b₂
  unfold step at eq
  rw [sub_add_cancel] at eq
  exact (sub_eq_sub_iff_add_eq_add.mp eq).trans (add_comm _ _)

theorem bad_key {x' y' : V} (hx : x ∉ A) (hx' : x' ∉ A)
    (bad : ¬ok f g h x y) (bad' : ¬ok f g h x' y') :
    (x+y+y)-(x'+y'+y') ∈ constants g := by
  let p := x'+y'+y'
  have h₀ (z : V) (hz : z-y ∉ A) :
      h z + g (x+y+y-z) = h (x+y) + g y := by
    have he := c.reflect r hx (t:=z-(x+y)) (by rwa [show x+(z-(x+y))=z-y by abel]) bad
    rwa [add_sub_cancel,show y-(z-(x+y))=x+y+y-z by abel] at he
  have h₁ (z : V) (hz : z-y' ∉ A) :
      h z + g (p-z) = h (x'+y') + g y' := by
    have he := c.reflect r hx' (t:=z-(x'+y')) (by rwa [show x'+(z-(x'+y'))=z-y' by abel]) bad'
    rwa [add_sub_cancel,show y'-(z-(x'+y'))=p-z by unfold p; abel] at he
  have h₂ := r.few
  have h₃ := r.start
  have hm := r.size
  apply flat_of_near (m := A.card + A.card) (by omega) c r
    (w := (h (x+y) + g y) - (h (x'+y') + g y'))
  have ready := ((Most.outside A).via (Equiv.subRight y)).both
    ((Most.outside A).via (Equiv.subRight y'))
  apply (ready.via (Equiv.subLeft p)).mono
  intro u' hu
  let z := p-u'
  rw [← h₀ z hu.1, ← h₁ z hu.2]
  unfold step
  rw [show p-z = u' by unfold z;abel,
      show x+y+y-z = u'+((x+y+y)-(x'+y'+y')) by unfold z p;abel]
  abel

end Control
end Primrose.SignedPart.Pure
