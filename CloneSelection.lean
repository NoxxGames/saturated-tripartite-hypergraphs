module

public import PinsTen

@[expose] public section

/-! Choosing a disjoint set of repeated neutral triples.
The newly allocated rows have only offset zero and avoid both the
exceptional baseline row and its possible partner. -/
namespace Primrose
open Finset Ten

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]
variable {a : V → V} {S : V → Finset V}

/-- The selected singleton rows have individually unique baseline labels.
The construction includes the boundary p=0. -/
theorem choose_neutral_copies (p : ℕ) (b : V) (ha : ∀ i, i ≠ b → a i = i)
    (hz : ∀ i, 0 ∈ S i)
    (enough : p + (special S univ).card + 2 ≤ Fintype.card V)
    (space : 2*p ≤ Fintype.card V+1) :
    ∃ (x y z : Fin p ↪ V),
       (∀ j, S (x j) = {0}) ∧
       (∀ j i, a i = a (x j) → i = x j) ∧
       (∀ j, x j ≠ b) ∧
       (∀ j, z j = a (x j) + y j) := by
  let T := univ \ insert b (insert (a b) (special S univ))
  have ht : Fintype.card (Fin p) ≤ Fintype.card ↥T := by
    rw [Fintype.card_fin, Fintype.card_coe]
    unfold T
    rw [card_univ_sdiff]
    have := card_insert_le (a b) (special S univ)
    have := card_insert_le b (insert (a b) (special S univ))
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ht
  let x := e.trans (Function.Embedding.subtype (fun i => i ∈ T))
  have good (j : Fin p) : x j ≠ b ∧ x j ≠ a b ∧ x j ∉ special S univ := by
    have h : x j ∈ T := (e j).property
    simpa only [T,mem_sdiff,mem_univ,true_and,mem_insert,not_or] using h
  obtain ⟨y,z,hy,hz',hoff⟩ := realize_offsets (fun i => a (x i)) (fun _ => 0) univ
    (by simpa using space)
  rw [coe_univ,Set.injOn_univ] at hy hz'
  refine ⟨x,⟨y,hy⟩,⟨z,hz'⟩,?_,?_,fun j => (good j).1,?_⟩
  · intro j
    apply eq_of_subset_of_card_le _ ?_
    · intro v hv
      exact mem_singleton.mpr (Ten.nonspecial_zero (fun i _ => hz i)
        (mem_univ _) (good j).2.2 hv)
    · rw [card_singleton]
      exact card_pos.mpr ⟨0,hz _⟩
  · intro j i h
    rw [ha _ (good j).1] at h
    by_cases hi : i=b
    · subst i
      exact ((good j).2.1 h.symm).elim
    · rwa [ha i hi] at h
  · intro j
    have he := hoff j (mem_univ _)
    change z j - y j - a (x j) = 0 at he
    exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp he)
end Primrose
