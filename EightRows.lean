module

public import EightTests

@[expose] public section

/-! # Appendix B. Counting anchored rows by incidence

There are 21 anchored triples. Each extends to a tetrahedron in four ways,
and each anchored tetrahedron contains three anchored triples.
-/
namespace Primrose.Bounds.Eight
open Finset

theorem incidence {α β : Type} (S : Finset α) (T : Finset β) (r : α → β → Prop)
    [∀ a b, Decidable (r a b)] :
    (∑ a ∈ S, (T.filter fun b => r a b).card) =
      ∑ b ∈ T, (S.filter fun a => r a b).card := by
  simp only [card_filter]
  rw [sum_comm]

variable {V : Type} [AddCommGroup V] [DecidableEq V] [Fintype V]
  {A T : Finset V}

theorem mem_three : T ∈ rows V 3 ↔ T.card = 3 ∧ 0 ∈ T := by simp [mem_rows]

theorem mem_four : A ∈ rows V 4 ↔ A.card = 4 ∧ 0 ∈ A ∧ (∑ a ∈ A, a) ≠ 0 := by
  simp [mem_rows]

theorem subtriples (A : Finset V) :
    (rows V 3).filter (fun T => T ⊆ A) = (A.powersetCard 3).filter ({0} ⊆ ·) := by
  ext T
  simp only [mem_filter, mem_three, mem_powersetCard, singleton_subset_iff]
  tauto

theorem count_subtriples (h0 : 0 ∈ A) :
    ((rows V 3).filter (fun T => T ⊆ A)).card = (A.card - 1).choose 2 := by
  rw [subtriples A, card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr h0)
    (by simp), card_singleton]

theorem three_count (m : Fintype.card V = 8) : (rows V 3).card = 21 := by
  have h := count_subtriples (mem_univ (0 : V))
  simpa [card_univ, m, show Nat.choose (8 - 1) (3 - 1) = 21 by decide] using h

theorem triples_per_four (ha : A ∈ rows V 4) :
    ((rows V 3).filter (fun T => T ⊆ A)).card = 3 := by
  obtain ⟨hc, h0, _⟩ := mem_four.mp ha
  rw [count_subtriples h0, hc]
  decide

variable [Module (ZMod 2) V]

/-- Exactly one of the five outside points would complete a plane. -/
theorem extensions (ht : T ∈ rows V 3) :
    (rows V 4).filter (fun A => T ⊆ A) =
      ((univ \ T).erase (∑ a ∈ T, a)).image (fun x => insert x T) := by
  obtain ⟨hc, h0⟩ := mem_three.mp ht
  ext A
  rw [mem_filter, mem_four, mem_image]
  constructor
  · rintro ⟨⟨ha, _, hsum⟩, hsub⟩
    obtain ⟨x, hx, rfl⟩ := exists_eq_insert_iff.mpr ⟨hsub, by omega⟩
    rw [sum_insert hx] at hsum
    have hn : x ≠ ∑ a ∈ T, a := fun h => hsum (by rw [h, ZModModule.add_self])
    exact ⟨x, mem_erase.mpr ⟨hn, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hn, h⟩ := mem_erase.mp hx
    have hxt := (mem_sdiff.mp h).2
    refine ⟨⟨by rw [card_insert_of_notMem hxt, hc], mem_insert_of_mem h0, ?_⟩,
      subset_insert _ _⟩
    rw [sum_insert hxt]
    exact fun he => hn (binary_eq_zero he)

theorem fours_per_triple (m : Fintype.card V = 8) (ht : T ∈ rows V 3) :
    ((rows V 4).filter (fun A => T ⊆ A)).card = 4 := by
  have hc := (mem_three.mp ht).1
  have hx : (∑ a ∈ T, a) ∈ univ \ T := mem_sdiff.mpr ⟨mem_univ _, triple_gap hc⟩
  have hi : Set.InjOn (fun x => insert x T) ↑((univ \ T).erase (∑ a ∈ T, a)) := by
    intro x h y _ he
    exact (insert_inj (mem_sdiff.mp (mem_of_mem_erase h)).2).mp he
  rw [extensions ht, card_image_of_injOn hi, card_erase_of_mem hx, card_univ_sdiff, hc, m]

theorem four_count (m : Fintype.card V = 8) : (rows V 4).card = 28 := by
  have h := incidence (rows V 3) (rows V 4) (fun T A => T ⊆ A)
  rw [sum_congr rfl (fun _ ht => fours_per_triple m ht),
    sum_congr rfl (fun _ ha => triples_per_four ha), sum_const, sum_const, three_count m,
    smul_eq_mul, smul_eq_mul] at h
  omega

end Primrose.Bounds.Eight
