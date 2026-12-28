module

public import SignedPresentation

@[expose] public section

/-! Theorem 13: pure-edge shift comparisons at and above the sharp threshold.
All target groups are arbitrary additive abelian groups. -/
namespace Primrose.SignedPart

open Finset

namespace Most

variable {G : Type} {p q : G → Prop} {m n : ℕ}

/-- When two conditions fail at a common input, their combined bad set
costs one less. We will use this only for actual, witnessed failures. -/
theorem overlap (hp : Most m p) (hq : Most n q) {x : G} (hx : ¬ p x) (hy : ¬ q x) :
    Most (m+n-1) (fun t => p t ∧ q t) := by
  classical
  obtain ⟨A,a,f⟩ := hp
  obtain ⟨B,b,g⟩ := hq
  have ha : x ∈ A := Classical.byContradiction fun h => hx (f x h)
  have hb : x ∈ B := Classical.byContradiction fun h => hy (g x h)
  have e := card_union_add_card_inter A B
  have pos : 0 < (A ∩ B).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨ha,hb⟩⟩
  exact ⟨A ∪ B, by omega, fun i hi =>
    ⟨f _ (fun h => hi (mem_union_left _ h)), g _ (fun h => hi (mem_union_right _ h))⟩⟩

theorem agree [Fintype G] {W : Type} {f : G → W} {a b : W}
    (ha : Most m (fun x => f x = a)) (hb : Most n (fun x => f x = b))
    (size : m+n < Fintype.card G) : a = b := by
  obtain ⟨_,e,e'⟩ := (ha.both hb).pick size
  exact e.symm.trans e'

theorem lower [Fintype G] [DecidablePred p] (hp : Most m p) :
    Fintype.card G ≤ (univ.filter p).card + m := by
  have e := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ] at e
  have h := hp.count (univ.filter fun i => ¬ p i) (fun _ hi => (mem_filter.mp hi).2)
  omega

/-- Three different values with at most n exceptions apiece cannot fit. -/
theorem at_most_two [Fintype G] {W : Type} {f : G → W} {a b c : W}
    (ha : Most n (fun x => f x = a)) (hb : Most n (fun x => f x = b))
    (hc : Most n (fun x => f x = c)) (size : 3*n < 2*Fintype.card G)
    (ab : b ≠ a) (ac : c ≠ a) : b = c := by
  classical
  by_contra bc
  let S := fun w => univ.filter (fun x => f x = w)
  have dis (u v) (ne : u ≠ v) : Disjoint (S u) (S v) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    exact ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have h := card_le_univ ((S b ∪ S c) ∪ S a)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis _ _ ab,dis _ _ ac⟩),
      card_union_of_disjoint (dis _ _ bc)] at h
  have a' : Fintype.card G ≤ (S a).card + n := ha.lower
  have b' : Fintype.card G ≤ (S b).card + n := hb.lower
  have c' : Fintype.card G ≤ (S c).card + n := hc.lower
  omega

end Most

namespace Pure

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  {f g h : V → W} {A : Finset V} {u : ℕ} {x y z s t : V}

def step (g : V → W) (t y : V) := g (y+t) - g y

def flat (g : V → W) (t : V) : Prop := ∀ x y : V, step g t x = step g t y

/-- A row is good at y when the addition identity really holds. -/
def ok (f g h : V → W) (x y : V) := f x + g y = h (x+y)

structure Control (A : Finset V) (f g h : V → W) (u : ℕ) : Prop where
  row : ∀ x ∉ A, Most u (ok f g h x)
  col : ∀ y : V, Most u (fun x => x ∉ A → ok f g h x y)
  sym : ∀ z : V, Most u (fun x => x ∉ A → ok f g h x (z-x))

structure Threshold [Fintype V] (A : Finset V) (u : ℕ) : Prop where
  few : A.card ≤ u-1
  start : 2 ≤ u
  size : 4*u-1 ≤ Fintype.card V

theorem control_of_agrees [Fintype V] {P : V → V → Prop} (hp : Thin P u)
    (H : Agrees A ∅ ∅ P f g h) : Control A f g h u := by
  refine ⟨fun x hx => (hp.row x).mono fun y hy => H x hx y (notMem_empty _) (notMem_empty _) hy,
          fun y => (hp.col y).mono fun x hxy hx => H x hx y (notMem_empty _) (notMem_empty _) hxy,
          fun z => (hp.sym z).mono fun x hxz hx => H x hx _ (notMem_empty _) (notMem_empty _) hxz⟩

theorem horizontal (t : V) (h₁ : ok f g h (x+t) y) (h₂ : ok f g h x (y+t)) :
    step g t y = step f t x := by
  unfold ok at h₁ h₂
  rw [show x+(y+t) = x+t+y by abel, ← h₁] at h₂
  unfold step
  calc
    _ = f x + g (y+t) - f x - g y := by abel
    _ = _ := by rw [h₂];abel

theorem vertical (t : V) (h₁ : ok f g h (x+t) y) (h₂ : ok f g h x y) :
    step h t (x+y) = step f t x := by
  unfold ok at h₁ h₂
  unfold step
  rw [show x+y+t = x+t+y by abel, ← h₁, ← h₂]
  abel

namespace Control
variable (c : Control A f g h u)
include c

theorem gCommon (hx : x ∉ A) (hxt : x+t ∉ A) :
    Most (u+u) (fun w => step g t w = step f t x) :=
  ((c.row _ hxt).both ((c.row x hx).via (Equiv.addRight t))).mono
    (fun _ eq => horizontal _ eq.1 eq.2)

theorem hCommon (hx : x ∉ A) (hxt : x+t ∉ A) :
    Most (u+u) (fun w => step h t w = step f t x) := by
  have S := ((c.row _ hxt).both (c.row x hx)).mono
    (Q := fun y => step h t (x+y) = step f t x) (fun _ eq => vertical _ eq.1 eq.2)
  exact (S.via (Equiv.subLeft x |>.trans (Equiv.neg V))).mono
    (fun z he => by simpa [sub_eq_add_neg, add_comm,add_left_comm,add_assoc] using he)

variable [Fintype V] (r : Threshold A u)
include r

theorem gReal (y t : V) : ∃ x, x ∉ A ∧ x+t ∉ A ∧ step g t y = step f t x := by
  have ⟨_,_,_⟩ := r
  obtain ⟨x,hx,ht,h₁,h₂⟩ := ((Most.outside A).both (((Most.outside A).via (Equiv.addRight t)).both
    (((c.col y).via (Equiv.addRight t)).both (c.col (y+t))))).pick (by omega)
  exact ⟨x,hx,ht,horizontal t (h₁ ht) (h₂ hx)⟩

theorem hReal (z t : V) : ∃ x, x ∉ A ∧ x+t ∉ A ∧ step h t z = step f t x := by
  have ⟨_,_,_⟩ := r
  obtain ⟨x,hx,ht,h₁,h₂⟩ := ((Most.outside A).both (((Most.outside A).via (Equiv.addRight t)).both
    (((c.sym (z+t)).via (Equiv.addRight t)).both (c.sym z)))).pick (by omega)
  have f₁ : ok f g h (x+t) (z-x) := by
    have he := h₁ ht
    change ok _ _ _ (x+t) (z+t-(x+t)) at he
    rwa [add_sub_add_right_eq_sub] at he
  have he := vertical t f₁ (h₂ hx)
  rw [add_sub_cancel] at he
  exact ⟨x,hx,ht,he⟩

theorem gOccurs (y t : V) : Most (u+u) (fun w => step g t w = step g t y) := by
  obtain ⟨x,hx,ht,he⟩ := c.gReal r y t
  rw [he]
  exact c.gCommon hx ht

theorem hOccurs (z t : V) : Most (u+u) (fun w => step g t w = step h t z) := by
  obtain ⟨x,hx,ht,he⟩ := c.hReal r z t
  rw [he]
  exact c.gCommon hx ht

end Control
end Pure
end Primrose.SignedPart
