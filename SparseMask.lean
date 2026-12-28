module

public import Damage

@[expose] public section

/-! Counting excluded choices and transferring deletion budgets. -/

namespace Primrose
open Finset

namespace SignedPart

variable {G I J : Type} {u v : ℕ}

/-- P fails on at most u inputs. No choices of witnesses on different
slices have to be compatible. -/
def Most (u : ℕ) (P : G → Prop) : Prop :=
  ∃ E : Finset G, E.card ≤ u ∧ ∀ x, x ∉ E → P x

namespace Most
variable {P Q : G → Prop}

theorem outside (X : Finset G) : Most X.card (fun x => x ∉ X) :=
  ⟨X, le_rfl, fun _ h => h⟩

theorem all (h : ∀ x, P x) : Most u P :=
  ⟨∅, by simp, fun x _ => h x⟩

theorem mono (h : Most u P) (f : ∀ x, P x → Q x) : Most u Q :=
  let ⟨E,hn,hp⟩ := h
  ⟨E,hn,fun x hx => f x (hp _ hx)⟩

theorem weaken (h : Most u P) (l : u ≤ v) : Most v P :=
  let ⟨E,hn,hp⟩ := h
  ⟨E,hn.trans l,hp⟩

theorem both (a : Most u P) (b : Most v Q) : Most (u+v) (fun x => P x ∧ Q x) := by
  classical
  obtain ⟨X,hx,fx⟩ := a
  obtain ⟨Y,hy,fy⟩ := b
  refine ⟨X ∪ Y, (card_union_le _ _).trans (Nat.add_le_add hx hy), ?_⟩
  exact fun i hi => ⟨fx i (fun h => hi (mem_union_left _ h)),fy i (fun h => hi (mem_union_right _ h))⟩

theorem via (a : Most u P) (e : I ≃ G) : Most u (fun x => P (e x)) := by
  classical
  obtain ⟨X,hx,fx⟩ := a
  exact ⟨X.image e.symm,card_image_le.trans hx,fun i hi =>
    fx _ (fun h => hi (mem_image.mpr ⟨e i,h,e.symm_apply_apply i⟩))⟩

theorem pick [Fintype G] (a : Most u P) (size : u < Fintype.card G) :
    ∃ x, P x := by
  obtain ⟨X,hx,fx⟩ := a
  obtain ⟨x,_,h⟩ := exists_mem_notMem_of_card_lt_card
    (show X.card < (univ : Finset G).card by rw [card_univ]; exact lt_of_le_of_lt hx size)
  exact ⟨x,fx x h⟩

theorem count [Fintype G] (a : Most u P) (s : Finset G)
    (kill : ∀ x ∈ s, ¬ P x) : s.card ≤ u := by
  obtain ⟨X,hx,fx⟩ := a
  refine (card_le_card ?_).trans hx
  exact fun i h => Classical.byContradiction (fun h' => kill i h (fx i h'))

/-- Pull back a set of bad pairs using a map recovering the tested coordinate. -/
theorem project [Fintype I] {R : I → Prop} [DecidablePred R]
    (n : (univ.filter R).card ≤ u) (p : I → G) (lift : G → I)
    (recover : ∀ x, p (lift x) = x) :
    Most u (fun x => ¬ R (lift x)) := by
  classical
  refine ⟨(univ.filter R).image p,card_image_le.trans n,?_⟩
  exact fun x hx hr => hx (mem_image.mpr ⟨lift x,mem_filter.mpr ⟨mem_univ _,hr⟩,recover x⟩)

end Most

variable {V : Type} [Fintype I] [Fintype V] {R : I → V → V → Prop}

theorem on_row (h : Damage.budget R u) (i : I) (z : V → V) :
    Most u (fun y => ¬ R i y (z y)) := by
  classical
  exact Most.project (h.1 i) Prod.fst (fun y => (y,z y)) (fun _ => rfl)

theorem on_col (h : Damage.budget R u) (y : V) (x : V → I) (z : V → V)
    (p : I × V → V) (inv : ∀ i, p (x i, z i) = i) :
    Most u (fun i => ¬ R (x i) y (z i)) := by
  classical
  exact Most.project (h.2.1 y) p (fun i => (x i,z i)) inv

theorem on_symbol (h : Damage.budget R u) (z : V) (x : V → I) (y : V → V)
    (p : I × V → V) (inv : ∀ i, p (x i,y i) = i) :
    Most u (fun i => ¬ R (x i) (y i) z) := by
  classical
  exact Most.project (h.2.2 z) p (fun i => (x i,y i)) inv

/-- For addition cells (x,y,x+y), both y and z individually recover x
in a fixed column or symbol. The representative function may repeat off
the domain of interest without affecting any bound. -/
structure Thin [AddCommGroup V] (P : V → V → Prop) (u : ℕ) : Prop where
  row : ∀ x, Most u (fun y => P x y)
  col : ∀ y, Most u (fun x => P x y)
  sym : ∀ z, Most u (fun x => P x (z-x))

theorem thin_mask [AddCommGroup V] (h : Damage.budget R u) (i : V → I) :
    Thin (fun x y => ¬ R (i x) y (x+y)) u where
  row x := on_row h (i x) (fun y => x+y)
  col y := on_col h y i (fun x => x+y) (fun q => q.2-y) (fun x => add_sub_cancel_right x y)
  sym z := by
    have h₀ := on_symbol h z i (fun x => z-x) (fun q => z-q.2)
      (fun _ => sub_sub_cancel _ _)
    exact h₀.mono (fun x hx => by rw [add_sub_cancel]; exact hx)

end SignedPart
end Primrose
