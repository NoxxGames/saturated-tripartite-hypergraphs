module

public import CloneSelection
public import General

@[expose] public section

/-!
# Copying neutral incidences in all three parts (v10 §6)

Each new vertex has a label in the old field of names. The three projections
to old names need not agree. Every permutation step treats the three axes
separately, including mixed insertions whose copies have distinct origins.
-/

namespace Primrose.Clones

open Finset Ten

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {p : ℕ}
abbrev Side (G : Type) (p : ℕ) := G ⊕ Fin p

def down (x : Fin p ↪ G) : Side G p → G := Sum.elim id x

def row (a : G → G) (x : Fin p ↪ G) (i : Side G p) : G := a (down x i)

def lists (S : G → Finset G) (x : Fin p ↪ G) (i : Side G p) : Finset G := S (down x i)

def up (p : ℕ) (g : G) : Side G p := .inl g

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
lemma down_up (x : Fin p ↪ G) (i : G) : down x (up p i) = i := rfl

section Witness
variable {a : G → G} {S : G → Finset G} {x y z : Fin p ↪ G}

omit [DecidableEq G] [Fintype G] in
lemma chart_iff (i j k : Side G p) :
    Host.chart (row a x) (down y) (down z) (lists S x) i j k ↔
    member a S (down x i) (down y j) (down z k) := Iff.rfl

omit [DecidableEq G] [Fintype G] in
lemma full (h : completePairs a S) (x y z : Fin p ↪ G) :
    Host.complete (Host.chart (row a x) (down y) (down z) (lists S x)) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    obtain ⟨k,hk⟩ := h.1 (down x i) (down y j)
    exact ⟨up p k,hk⟩
  · intro i k
    obtain ⟨j,hj⟩ := h.2.1 (down x i) (down z k)
    exact ⟨up p j,hj⟩
  · intro j k
    obtain ⟨i,hi⟩ := h.2.2 (down y j) (down z k)
    exact ⟨up p i,hi⟩

omit [DecidableEq G] in
lemma keep_charge (neutral : ∀ j, z j = a (x j) + y j) :
    Host.charge (row a x) (down y) (down z) = target a := by
  unfold Host.charge target
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ g : G,g) + (∑ i,z i) - ((∑ g : G,g) + ∑ i, y i) -
    ((∑ g : G,a g) + ∑ i,a (x i)) = _
  simp_rw [neutral]
  rw [sum_add_distrib]; abel

omit [DecidableEq G] in
lemma no_match (neutral : ∀ j, z j = a (x j) + y j)
    (zeroOnly : ∀ j, S (x j) = {0}) (no : ¬ reach S univ (target a)) :
    ¬ ∃ σ τ : Side G p ≃ Side G p, ∀ i,
        Host.chart (row a x) (down y) (down z) (lists S x) i (σ i) (τ i) := by
  rintro ⟨σ,τ,h⟩
  let f := fun i => down z (τ i) - down y (σ i) - row a x i
  have sum : (∑ i,f i) = target a := by
    unfold f
    rw [sum_sub_distrib,sum_sub_distrib, τ.sum_comp (down z), σ.sum_comp (down y)]
    exact keep_charge neutral
  have hz (j : Fin p) : f (.inr j) = 0 := by
    have ht : f (.inr j) ∈ S (x j) := h _
    exact mem_singleton.mp ((zeroOnly j) ▸ ht)
  rw [Fintype.sum_sum_type, sum_eq_zero (fun j _ => hz j),add_zero] at sum
  exact no ⟨fun i => f (.inl i),fun i _ => h _,sum⟩

omit [AddCommGroup G] [Fintype G] in
lemma old_name (x : Fin p ↪ G) (j : Side G p) (i : Side G p) :
    down x ((Equiv.swap j (up p (down x j))) i) = down x i :=
  Equiv.apply_swap_eq_self (v:=down x) (show down x j = down x (up p (down x j)) from rfl) i

lemma saturate (neutral : ∀ j, z j = a (x j) + y j)
    (zeroOnly : ∀ j, S (x j) = {0}) (sat : saturated S univ (target a)) :
    Host.sat (Host.chart (row a x) (down y) (down z) (lists S x)) := by
  refine ⟨no_match neutral zeroOnly sat.1, ?_⟩
  intro i j k hmiss
  have phys := (Displacement.actual_saturation (a:=a) (S:=S) rfl).mpr sat
  obtain ⟨σ,τ,hσ,hτ,old⟩ := repair_uses_insertion (i:=down x i)
    (b:=down y j) (c:=down z k) phys hmiss
  let A := Equiv.swap i (up p (down x i))
  let B := Equiv.swap j (up p (down y j))
  let C := Equiv.swap k (up p (down z k))
  let F := Equiv.sumCongr σ (Equiv.refl (Fin p))
  let H := Equiv.sumCongr τ (Equiv.refl (Fin p))
  refine ⟨A.trans (F.trans B), A.trans (H.trans C), ?_⟩
  intro v
  change Host.chart _ _ _ _ v (B (F (A v))) (C (H (A v))) ∨
    (v=i ∧ B (F (A v))=j ∧ C (H (A v))=k)
  by_cases hv : v=i
  · subst v
    right
    have hai : A i = up p (down x i) := Equiv.swap_apply_left _ _
    rw [hai]
    change i=i ∧ B (up p (σ (down x i))) = j ∧ C (up p (τ (down x i))) = k
    rw [hσ,hτ]
    exact ⟨rfl,Equiv.swap_apply_right _ _, Equiv.swap_apply_right _ _⟩
  left
  rw [chart_iff, show down y (B (F (A v))) = _ from old_name y j (F (A v)),
    show down z (C (H (A v))) = _ from old_name z k (H (A v)),
    ← show down x (A v) = down x v from old_name x i v]
  have hn : A v ≠ up p (down x i) := by
    intro h
    exact hv (A.injective (h.trans (Equiv.swap_apply_left _ _).symm))
  cases he : A v with
  | inl t =>
    have ne : t ≠ down x i := by
      intro e
      apply hn
      rw [he,e];rfl
    exact old _ ne
  | inr t =>
    change z t - y t - a (x t) ∈ S (x t)
    rw [neutral,add_sub_cancel_right,sub_self,zeroOnly]
    exact mem_singleton_self _

end Witness

end Primrose.Clones
