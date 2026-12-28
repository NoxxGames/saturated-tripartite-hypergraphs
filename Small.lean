module

public import Model

@[expose] public section

/-! The small-neighbour obstruction, with a direct four-point argument.
All computations in the proof are over an arbitrary binary vector space.
No ambient cardinality or coordinate enumeration is used. -/

namespace Primrose
open Finset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
abbrev lin (A : Finset V) := Submodule.span (ZMod 2) (A : Set V)

-- The left summand cannot be enlarged without enlarging the pair sumset.
def MaxLeft (A B : Finset V) : Prop :=
  ∀ g : V, (∀ b ∈ B, ∃ a ∈ A, ∃ b' ∈ B, g + b = a + b') → g ∈ A

theorem binary_subset_sum {S : Finset V} {x : V} (h : x ∈ lin S) :
    ∃ T : Finset V, T ⊆ S ∧ ∑ t ∈ T, t = x := by
  classical
  induction h using Submodule.span_induction with
  | mem a ha => exact ⟨{a}, singleton_subset_iff.mpr ha, by simp⟩
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hy
    refine ⟨(s ∪ t) \ (s ∩ t), sdiff_subset.trans (union_subset hs ht), ?_⟩
    rw [sum_sdiff_eq_sub inter_subset_union, ZModModule.sub_eq_add, sum_union_inter]
  | smul c x _ hx =>
    have hb : c = 0 ∨ c = 1 := by revert c; decide
    rcases hb with rfl | rfl
    · exact ⟨∅, empty_subset _, by simp⟩
    · simpa using hx

theorem subset_sum_erase [DecidableEq V] {A : Finset V} {x : V} (h : x ∈ lin A) :
    ∃ T : Finset V, T ⊆ A.erase 0 ∧ ∑ t ∈ T, t = x := by
  obtain ⟨T,hT,hx⟩ := binary_subset_sum h
  exact ⟨T.erase 0, erase_subset_erase _ hT, (sum_erase T (f := fun z => z) rfl).trans hx⟩

-- A three-point allowance containing zero has just one missing point in its span.
theorem plane_gap {A : Finset V} (h0 : 0 ∈ A) (h3 : A.card = 3) :
    ∃ h ∈ lin A, h ∉ A ∧ ∀ y ∈ lin A, y ∈ A ∨ y = h := by
  classical
  have hc : (A.erase 0).card = 2 := by rw [card_erase_of_mem h0,h3]
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hc
  have hA : A = {0,a,b} := by rw [← he, insert_erase h0]
  have ha : a ∈ A.erase 0 := by rw [he]; simp
  have hb : b ∈ A.erase 0 := by rw [he]; simp
  obtain ⟨ha0,haA⟩ := mem_erase.mp ha
  obtain ⟨hb0,hbA⟩ := mem_erase.mp hb
  have hne : a + b ∉ A := by
    rw [hA]
    simp only [mem_insert, mem_singleton]
    rintro (h|h|h)
    · exact hab (add_right_cancel (h.trans (ZModModule.add_self b).symm))
    · exact hb0 (add_left_cancel (h.trans (add_zero a).symm))
    · exact ha0 (add_right_cancel (h.trans (zero_add b).symm))
  have hp : a+b ∈ lin A := (lin A).add_mem (Submodule.subset_span haA) (Submodule.subset_span hbA)
  let F := (A.erase 0).powerset.image (fun s : Finset V => ∑ x ∈ s, x)
  have into : ∀ x ∈ lin A, x ∈ F := by
    intro x hx
    obtain ⟨T,hT,hs⟩ := subset_sum_erase hx
    exact mem_image.mpr ⟨T,mem_powerset.mpr hT,hs⟩
  have sub : insert (a+b) A ⊆ F :=
    insert_subset_iff.mpr ⟨into _ hp, fun _ hy => into _ (Submodule.subset_span hy)⟩
  have eq : insert (a+b) A = F := by
    refine eq_of_subset_of_card_le sub ?_
    rw [card_insert_of_notMem hne, h3]
    exact card_image_le.trans (by rw [card_powerset, hc]; decide)
  refine ⟨_,hp,hne,?_⟩
  intro y hy
  have h := into y hy
  rw [← eq,mem_insert] at h
  exact h.symm

theorem two_point_span {A : Finset V} (h0 : 0 ∈ A) (h2 : A.card = 2) :
    ∀ x ∈ lin A, x ∈ A := by
  classical
  intro x hx
  obtain ⟨T,ht,he⟩ := subset_sum_erase hx
  have c := card_le_card ht
  rw [card_erase_of_mem h0,h2] at c
  by_cases hv : T.card = 0
  · rw [card_eq_zero.mp hv, sum_empty] at he
    rwa [← he]
  obtain ⟨a,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
  rw [sum_singleton] at he
  rw [← he]
  exact (mem_erase.mp (ht (mem_singleton_self a))).2

end Primrose
