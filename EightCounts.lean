module

public import EightPairs

@[expose] public section

/-! # Appendix B. Exhaustiveness on the named side-eight binary group

The semantic filter below quantifies over all pairs passing the tests.
It is identified analytically with a disjoint union of the two constructed
families. No table or enumeration oracle is assumed.
-/
namespace Primrose.Bounds.Eight
open Finset

/-- A finset of two rows identifies exactly the two orders, also on the diagonal. -/
theorem pair_equality {α : Type} [DecidableEq α] {a b c d : α} :
    ({a, b} : Finset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro he
    have ha : a ∈ ({c, d} : Finset α) := by rw [← he]; simp
    have hb : b ∈ ({c, d} : Finset α) := by rw [← he]; simp
    have hc : c ∈ ({a, b} : Finset α) := by rw [he]; simp
    have hd : d ∈ ({a, b} : Finset α) := by rw [he]; simp
    simp only [mem_insert, mem_singleton] at ha hb hc hd
    grind
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pair_comm _ _

variable {V : Type} [AddCommGroup V] [DecidableEq V] [Fintype V]
  [Module (ZMod 2) V] {A B : Finset V} {P : Finset (Finset V)} {k : ℕ}

omit [Fintype V] in
/-- A zero-sum anchored four-set is closed under addition. -/
theorem plane_closed (hc : A.card = 4) (h0 : 0 ∈ A) (hz : (∑ a ∈ A, a) = 0)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) : x + y ∈ A := by
  by_cases hx0 : x = 0
  · simpa [hx0] using hy
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  by_cases he : x = y
  · simpa [he, ZModModule.add_self] using h0
  have sub : ({0, x, y} : Finset V) ⊆ A :=
    insert_subset_iff.mpr ⟨h0, insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩⟩
  have hne : (0 : V) ∉ ({x, y} : Finset V) := by simp [Ne.symm hx0, Ne.symm hy0]
  have hcard : ({0, x, y} : Finset V).card + 1 = A.card := by
    rw [card_insert_of_notMem hne, card_pair_eq_two_iff.mpr he, hc]
  obtain ⟨w, hw, heq⟩ := exists_eq_insert_iff.mpr ⟨sub, hcard⟩
  rw [← heq, sum_insert hw, sum_insert hne, sum_pair he, zero_add] at hz
  rw [← binary_eq_zero hz, ← heq]
  exact mem_insert_self _ _

/-- The geometric definition of an anchored tetrahedron agrees exactly
with the nonzero-sum criterion used for counting. -/
theorem tetrahedron_iff (m : Fintype.card V = 8) :
    A ∈ rows V 4 ↔ A.card = 4 ∧ 0 ∈ A ∧ lin A = ⊤ := by
  rw [mem_four]
  constructor
  · rintro ⟨hc, h0, hn⟩
    exact ⟨hc, h0, top_unique (fun x _ => four_span m hc hn x)⟩
  · rintro ⟨hc, h0, htop⟩
    refine ⟨hc, h0, ?_⟩
    intro hz
    have all : ∀ x ∈ lin A, x ∈ A := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem _ h => exact h
      | zero => exact h0
      | add _ _ _ _ ha hb => exact plane_closed hc h0 hz ha hb
      | smul c x _ h =>
        have h2 : c = 0 ∨ c = 1 := by revert c; decide
        rcases h2 with rfl | rfl
        · simpa using h0
        · simpa using h
    have he : A = univ := eq_univ_of_forall fun x => all x (by rw [htop]; trivial)
    rw [he, card_univ, m] at hc
    contradiction

open Classical in
theorem tetrahedron_count (m : Fintype.card V = 8) :
    (univ.filter (fun A : Finset V => A.card = 4 ∧ 0 ∈ A ∧ lin A = ⊤)).card = 28 := by
  have he : univ.filter (fun A : Finset V => A.card = 4 ∧ 0 ∈ A ∧ lin A = ⊤) = rows V 4 := by
    ext A
    rw [mem_filter, and_iff_right (mem_univ _), tetrahedron_iff m]
  rw [he, four_count m]

/-- A target is recoverable even if the orientation of the two rows is forgotten. -/
theorem target_unique {C D : Finset V} {L M : V}
    (h : Tests A B L) (g : Tests C D M) (he : ({A, B} : Finset (Finset V)) = {C, D}) :
    L = M := by
  rcases pair_equality.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (g.missing L).mp ((h.missing L).mpr rfl)
  · exact (g.swap.missing L).mp ((h.missing L).mpr rfl)

open Classical in
/-- Direct definition, independent of the complement parametrization.
All anchored nonsingleton sizes and both row orientations are admitted. -/
noncomputable def passing (V : Type) [AddCommGroup V] [DecidableEq V] [Fintype V]
    [Module (ZMod 2) V] : Finset (Finset (Finset V)) :=
  univ.filter fun P => ∃ A B L, P = {A, B} ∧ Tests A B L

theorem mem_passing : P ∈ passing V ↔ ∃ A B L, P = {A, B} ∧ Tests A B L := by
  classical
  simp only [passing, mem_filter, mem_univ, true_and]

theorem exhaustive (m : Fintype.card V = 8) : passing V = pairs V 3 ∪ pairs V 4 := by
  ext P
  rw [mem_passing, mem_union, pairs_iff m, pairs_iff m]
  constructor
  · rintro ⟨A, B, L, rfl, ht⟩
    have oriented : ∀ U W : Finset V, Tests U W L → U.card ≤ W.card →
        (U.card = 3 ∨ U.card = 4) := by
      intro U W h ho
      have hh := h.sizes m
      have hl := h.three_le
      omega
    rcases le_total A.card B.card with ho | ho
    · exact (oriented A B ht ho).imp (fun h => ⟨A, B, L, ht, ho, h, rfl⟩)
        (fun h => ⟨A, B, L, ht, ho, h, rfl⟩)
    · exact (oriented B A ht.swap ho).imp (fun h => ⟨B, A, L, ht.swap, ho, h, pair_comm _ _⟩)
        (fun h => ⟨B, A, L, ht.swap, ho, h, pair_comm _ _⟩)
  · rintro (⟨A, B, L, h, _, _, he⟩ | ⟨A, B, L, h, _, _, he⟩) <;>
      exact ⟨A, B, L, he, h⟩

/-- Row-size profiles are taken without ordering the two names. -/
def profile (P : Finset (Finset V)) (r s : ℕ) : Prop :=
  ∃ A B : Finset V, P = {A, B} ∧ A.card = r ∧ B.card = s

theorem profile_iff (m : Fintype.card V = 8) {r s : ℕ} (hs : r ≤ s) (ht : r + s = 8) :
    P ∈ passing V ∧ profile P r s ↔ P ∈ pairs V r := by
  rw [mem_passing, pairs_iff m]
  constructor
  · rintro ⟨⟨A, B, L, he, h⟩, C, D, hf, hc, hd⟩
    have ord : C.card ≤ D.card := by omega
    have g : Tests C D L := by
      rcases pair_equality.mp (he.symm.trans hf) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact h.swap
    exact ⟨C, D, L, g, ord, hc, hf⟩
  · rintro ⟨A, B, L, h, _, ha, he⟩
    have hh := h.sizes m
    exact ⟨⟨A, B, L, he, h⟩, A, B, he, ha, by omega⟩

theorem disjoint_profiles (m : Fintype.card V = 8) : Disjoint (pairs V 3) (pairs V 4) := by
  refine disjoint_left.mpr fun P hp hq => ?_
  obtain ⟨A, B, _, h, _, ha, he⟩ := (pairs_iff m).mp hp
  obtain ⟨C, D, _, g, _, hc, hf⟩ := (pairs_iff m).mp hq
  have hd := g.sizes m
  rcases pair_equality.mp (he.symm.trans hf) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

open Classical in
noncomputable def bySize (V : Type) [AddCommGroup V] [DecidableEq V] [Fintype V]
    [Module (ZMod 2) V] (r s : ℕ) : Finset (Finset (Finset V)) :=
  (passing V).filter (fun P => profile P r s)

theorem bySize_eq (m : Fintype.card V = 8) {r s : ℕ} (hs : r ≤ s) (ht : r + s = 8) :
    bySize V r s = pairs V r := by
  classical
  ext P
  rw [bySize, mem_filter, profile_iff m hs ht]

theorem counts (m : Fintype.card V = 8) :
    (bySize V 3 5).card = 105 ∧ (bySize V 4 4).card = 70 ∧
    Disjoint (bySize V 3 5) (bySize V 4 4) ∧
    passing V = bySize V 3 5 ∪ bySize V 4 4 ∧ (passing V).card = 175 := by
  rw [bySize_eq m (by decide : 3 ≤ 5) (by decide), bySize_eq m (le_refl 4) (by decide)]
  refine ⟨three_five m, four_four m, disjoint_profiles m, exhaustive m, ?_⟩
  rw [exhaustive m, card_union_of_disjoint (disjoint_profiles m), three_five m, four_four m]

/-- Appendix B on the paper's named coordinate space. -/
theorem side_eight :
    (bySize (Binary 3) 3 5).card = 105 ∧ (bySize (Binary 3) 4 4).card = 70 ∧
    Disjoint (bySize (Binary 3) 3 5) (bySize (Binary 3) 4 4) ∧
    passing (Binary 3) = bySize (Binary 3) 3 5 ∪ bySize (Binary 3) 4 4 ∧
    (passing (Binary 3)).card = 175 :=
  counts (by simp [Binary, ZMod.card])

end Primrose.Bounds.Eight
