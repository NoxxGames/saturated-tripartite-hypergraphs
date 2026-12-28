module

public import EightGeometry

@[expose] public section

/-! # Appendix B. Exact normalization and both last-row span tests

The domain includes all pairs of anchored nonsingleton allowances, including
pairs of equal lists. We first orient a pair by weakly increasing size.
-/
namespace Primrose.Bounds.Eight
open Finset

variable {V : Type} [AddCommGroup V] [DecidableEq V] [Fintype V]
  [Module (ZMod 2) V] {A B : Finset V} {L : V} {k : ℕ}

/-- The tests of side_eight_lists, with the missing target named explicitly. -/
structure Tests (A B : Finset V) (L : V) : Prop where
  zeroA : 0 ∈ A
  zeroB : 0 ∈ B
  bigA : 1 < A.card
  bigB : 1 < B.card
  missing : ∀ x, hole A B x ↔ x = L
  complementA : tr L A = univ \ B
  complementB : tr L B = univ \ A
  spanB : ∃ a ∈ A, L + a ∈ lin B
  spanA : ∃ b ∈ B, L + b ∈ lin A

theorem Tests.swap (h : Tests A B L) : Tests B A L := by
  refine ⟨h.zeroB, h.zeroA, h.bigB, h.bigA, ?_, h.complementB, h.complementA, h.spanA, h.spanB⟩
  intro x
  rw [← h.missing]
  unfold hole
  apply not_congr
  constructor <;> rintro ⟨a, ha, b, hb, he⟩ <;>
    exact ⟨b, hb, a, ha, (add_comm _ _).trans he⟩

theorem Tests.mate_eq (h : Tests A B L) : B = mate L A := by
  rw [mate, h.complementA]
  ext x
  simp only [mem_sdiff, mem_univ, true_and, not_not]

theorem Tests.target_out (h : Tests A B L) : L ∉ A := by
  have h0 := h.zeroB
  rwa [h.mate_eq, mem_mate, add_zero] at h0

theorem Tests.sizes (h : Tests A B L) (m : Fintype.card V = 8) :
    A.card + B.card = 8 := by
  have le : A.card ≤ 8 := (card_le_univ _).trans_eq m
  rw [h.mate_eq, mate_card m]
  omega

theorem Tests.three_le (h : Tests A B L) : 3 ≤ A.card := by
  have hbig := h.bigA
  by_contra hbad
  obtain ⟨b, hb, hspan⟩ := h.spanA
  rw [h.mate_eq, mem_mate] at hb
  exact hb (two_point_span h.zeroA (by omega) _ hspan)

theorem Tests.stabilizer (h : Tests A B L) : free A := by
  apply free_of_holes (L := L)
  rw [← h.mate_eq]
  exact h.missing

/-- The candidates for the smaller (or tied) row. -/
def rows (V : Type) [AddCommGroup V] [DecidableEq V] [Fintype V] (k : ℕ) :
    Finset (Finset V) :=
  (univ.powersetCard k).filter fun A =>
    0 ∈ A ∧ (k = 3 ∨ k = 4 ∧ (∑ a ∈ A, a) ≠ 0)

omit [Module (ZMod 2) V] in
theorem mem_rows : A ∈ rows V k ↔
    A.card = k ∧ 0 ∈ A ∧ (k = 3 ∨ k = 4 ∧ (∑ a ∈ A, a) ≠ 0) := by
  simp only [rows, mem_filter, mem_powersetCard, subset_univ, true_and]

theorem row_free (ha : A ∈ rows V k) : free A := by
  obtain ⟨hc, h0, h | ⟨h, hn⟩⟩ := mem_rows.mp ha
  · exact triple_free (hc.trans h)
  · exact (four_free_iff h0 (hc.trans h)).mpr hn

theorem Tests.first_row (h : Tests A B L) (m : Fintype.card V = 8) (ord : A.card ≤ B.card) :
    A ∈ rows V A.card := by
  refine mem_rows.mpr ⟨rfl, h.zeroA, ?_⟩
  have hc := h.sizes m
  have hl := h.three_le
  rcases (by omega : A.card = 3 ∨ A.card = 4) with h3 | h4
  · exact Or.inl h3
  · exact Or.inr ⟨h4, (four_free_iff h.zeroA h4).mp h.stabilizer⟩

/-- In the 3+5 case the point missing from the plane supplies a response.
In the 4+4 case both spans are full. -/
theorem tests_of_row (m : Fintype.card V = 8) (ha : A ∈ rows V k) (hl : L ∉ A) :
    Tests A (mate L A) L := by
  have hf := row_free ha
  obtain ⟨hc, h0, kind⟩ := mem_rows.mp ha
  have hb : 0 ∈ mate L A := by rwa [mem_mate, add_zero]
  have cb := mate_card m L A
  have hk : k = 3 ∨ k = 4 := kind.imp_right And.left
  refine ⟨h0, hb, by omega, by omega, unique_hole hf L, tr_mate _ _, mate_tr _ _, ?_, ?_⟩
  · refine ⟨0, h0, ?_⟩
    rcases kind with h3 | ⟨h4, hn⟩
    · exact five_span m (by omega) _
    · have he := mate_four_sum m (hc.trans h4) hn L
      exact four_span m (by omega) (by rwa [he]) _
  · rcases kind with h3 | ⟨h4, hn⟩
    · obtain ⟨g, hg, hgap, _⟩ := plane_gap h0 (hc.trans h3)
      refine ⟨L + g, ?_, ?_⟩
      · rwa [mem_mate, xcancel]
      · rwa [xcancel]
    · exact ⟨0, hb, four_span m (hc.trans h4) hn _⟩

/-- Complete equivalence, including every anchored list size examined. -/
theorem classification (m : Fintype.card V = 8) (ord : A.card ≤ B.card) :
    Tests A B L ↔ A ∈ rows V A.card ∧ L ∉ A ∧ B = mate L A := by
  refine ⟨fun h => ⟨h.first_row m ord, h.target_out, h.mate_eq⟩, ?_⟩
  rintro ⟨ha, hl, rfl⟩
  exact tests_of_row m ha hl

end Primrose.Bounds.Eight
