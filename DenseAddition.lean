module

public import SparseMask

@[expose] public section

/-! Lemma 4, with all four manuscript inequalities and arbitrary additive codomain.
A, B and C here name the sets of *missing* labels. -/
namespace Primrose
open Finset

namespace SignedPart

variable {V W : Type} [Fintype V] [AddCommGroup V] [AddCommGroup W]
variable {A B C : Finset V} {P : V → V → Prop} {u : ℕ} {f g h : V → W}

structure Room (A B C : Finset V) (u : ℕ) : Prop where
  rows : 2 * B.card + 2 * C.card + 4*u < Fintype.card V
  cols : 2 * A.card + C.card + 2*u < Fintype.card V
  add : 3 * min A.card B.card < Fintype.card V
  fill : A.card + B.card + u < Fintype.card V

def Agrees (A B C : Finset V) (P : V → V → Prop) (f g h : V → W) : Prop :=
  ∀ x ∉ A, ∀ y ∉ B, x + y ∉ C → P x y → f x + g y = h (x+y)

def AffineOn (A B C : Finset V) (f g h : V → W) : Prop :=
  ∃ (D : V →+ W) (p q : W),
    (∀ x ∉ A, f x = p + D x) ∧ (∀ y ∉ B, g y = q + D y) ∧
    (∀ z ∉ C, h z = p + q + D z)

theorem chain {L : Finset V} (hn : 3*L.card < Fintype.card V) (s t : V) :
    ∃ x : V, x ∉ L ∧ x+s ∉ L ∧ x+s+t ∉ L :=
  ((Most.outside L).both (((Most.outside L).via (Equiv.addRight s)).both
    ((Most.outside L).via ((Equiv.addRight s).trans (Equiv.addRight t))))).pick (by omega)

theorem additive_from_chain {L : Finset V} {D k : V → W}
    (hn : 3*L.card < Fintype.card V)
    (he : ∀ s x, x ∉ L → x+s ∉ L → k (x+s) - k x = D s) (s t : V) :
    D (s+t) = D s + D t := by
  obtain ⟨x,hx,hxs,hxt⟩ := chain hn s t
  rw [← he s x hx hxs, ← he t (x+s) hxs hxt,
      ← he (s+t) x hx (by rwa [← add_assoc]), ← add_assoc]
  abel

theorem affine_of_steps {L : Finset V} {D : V →+ W} {k : V → W}
    (hn : L.card < Fintype.card V)
    (he : ∀ s x, x ∉ L → x+s ∉ L → k (x+s) - k x = D s) :
    ∃ p, ∀ x ∉ L, k x = p + D x := by
  obtain ⟨x,hx⟩ := (Most.outside L).pick hn
  refine ⟨k x - D x, fun y hy => ?_⟩
  have E : x + (y-x) = y := by abel
  have eq := he (y-x) x hx (by rwa [E])
  rw [E,map_sub] at eq
  calc
    k y = k y - k x + k x := by abel
    _ = _ := by rw [eq]; abel

namespace Agrees
variable (H : Agrees A B C P f g h)
include H

omit [Fintype V] in
theorem bridge (t x y : V) (hx : x ∉ A) (hxt : x+t ∉ A) (hy : y ∉ B) (hyt : y+t ∉ B)
    (hz : x+t+y ∉ C) (h₁ : P (x+t) y) (h₂ : P x (y+t)) :
    f (x+t) - f x = g (y+t) - g y := by
  have E : x+(y+t) = x+t+y := by abel
  have eq := H x hx (y+t) hyt (by rwa [E]) h₂
  rw [E,← H _ hxt _ hy hz h₁] at eq
  calc
    _ = f (x+t) + g y - f x - g y := by abel
    _ = _ := by rw [← eq]; abel

variable (hp : Thin P u) (hr : Room A B C u)
include hp hr

theorem row_diff (t x w : V) (hx : x ∉ A) (hxt : x+t ∉ A)
    (hw : w ∉ A) (hwt : w+t ∉ A) : f (x+t) - f x = f (w+t) - f w := by
  have omitFor (v : V) := ((Most.outside C).via (Equiv.addLeft (v+t))).both
    ((hp.row (v+t)).both ((hp.row v).via (Equiv.addRight t)))
  have hsize := hr.rows
  obtain ⟨y,hy,hyt,⟨hc,h₁,h₂⟩,hc',h₃,h₄⟩ :=
    ((Most.outside B).both (((Most.outside B).via (Equiv.addRight t)).both
      ((omitFor x).both (omitFor w)))).pick (by omega)
  exact (H.bridge t x y hx hxt hy hyt hc h₁ h₂).trans
    (H.bridge t w y hw hwt hy hyt hc' h₃ h₄).symm

theorem both_steps :
    ∃ D : V →+ W, (∀ t x, x ∉ A → x+t ∉ A → f (x+t) - f x = D t) ∧
      (∀ t y, y ∉ B → y+t ∉ B → g (y+t) - g y = D t) := by
  have hs := hr.cols
  have pairs (t : V) : ∃ x : V, x ∉ A ∧ x+t ∉ A :=
    ((Most.outside A).both ((Most.outside A).via (Equiv.addRight t))).pick (by omega)
  choose a ha hat using pairs
  let D : V → W := fun t => f (a t+t)-f (a t)
  have fr (t x : V) (hx : x ∉ A) (hxt : x+t ∉ A) : f (x+t)-f x = D t :=
    H.row_diff hp hr t x (a t) hx hxt (ha t) (hat t)
  have gc (t y : V) (hy : y ∉ B) (hyt : y+t ∉ B) : g (y+t)-g y = D t := by
    obtain ⟨x,hx,hxt,hc,h₁,h₂⟩ :=
      ((Most.outside A).both (((Most.outside A).via (Equiv.addRight t)).both
        (((Most.outside C).via ((Equiv.addRight t).trans (Equiv.addRight y))).both
          (((hp.col y).via (Equiv.addRight t)).both (hp.col (y+t)))))).pick (by omega)
    exact (H.bridge t x y hx hxt hy hyt hc h₁ h₂).symm.trans (fr t x hx hxt)
  have add : ∀ t s, D (t+s) = D t + D s := by
    have hmin := hr.add
    by_cases hle : A.card ≤ B.card
    · exact additive_from_chain (by rwa [min_eq_left hle] at hmin) fr
    · exact additive_from_chain (by rwa [min_eq_right (le_of_not_ge hle)] at hmin) gc
  exact ⟨AddMonoidHom.mk' D add,fr,gc⟩

theorem affine : AffineOn A B C f g h := by
  obtain ⟨D,fr,gc⟩ := H.both_steps hp hr
  have hs := hr.fill
  obtain ⟨p,hp'⟩ := affine_of_steps (by omega) fr
  obtain ⟨q,hq⟩ := affine_of_steps (by omega) gc
  refine ⟨D,p,q,hp',hq,?_⟩
  intro z hz
  obtain ⟨x,hx,hy,he⟩ :=
    ((Most.outside A).both (((Most.outside B).via (Equiv.subLeft z)).both
      (hp.sym z))).pick (by omega)
  have eq : x + (z-x) = z := by abel
  have h₀ := H x hx (z-x) hy (by rwa [eq]) he
  rw [eq,hp' x hx,hq (z-x) hy,map_sub] at h₀
  rw [← h₀]; abel

end Agrees
end SignedPart

open SignedPart

/-- Dense addition with arbitrary abelian codomain, the precise four bounds
of Lemma 4. A, B and C are missing sets, so membership in the live domains
is expressed by nonmembership below. -/
theorem lemma4 {V W : Type} [Fintype V] [AddCommGroup V] [AddCommGroup W]
    {A B C : Finset V} {R : V → V → V → Prop} {u : ℕ} {f g h : V → W}
    (hu : Damage.budget R u)
    (hr : 2*B.card + 2*C.card + 4*u < Fintype.card V)
    (hc : 2*A.card + C.card + 2*u < Fintype.card V)
    (hm : 3*min A.card B.card < Fintype.card V)
    (hd : A.card + B.card + u < Fintype.card V)
    (eqn : ∀ x ∉ A, ∀ y ∉ B, x+y ∉ C → ¬ R x y (x+y) → f x + g y = h (x+y)) :
    ∃ (D : V →+ W) (p q : W),
      (∀ x ∉ A, f x = p + D x) ∧ (∀ y ∉ B, g y = q + D y) ∧
      (∀ z ∉ C, h z = p + q + D z) :=
  Agrees.affine (P := fun x y => ¬ R x y (x+y)) eqn (thin_mask hu id) ⟨hr,hc,hm,hd⟩

end Primrose
