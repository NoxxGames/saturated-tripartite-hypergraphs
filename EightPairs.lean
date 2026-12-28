module

public import EightRows

@[expose] public section

/-! # Appendix B. Unordered normalized pairs on a named group

The unordered pair {A,B} has cardinality one exactly when A = B. We keep
these diagonal pairs. No quotient by changes of anchor or basis is taken.
-/
namespace Primrose.Bounds.Eight
open Finset

variable {V : Type} [AddCommGroup V] [DecidableEq V] [Fintype V]
  {A B : Finset V} {P : Finset (Finset V)} {k : ℕ}

/-- Generate a whole family by choosing the smaller row, then the target. -/
def pairs (V : Type) [AddCommGroup V] [DecidableEq V] [Fintype V] (k : ℕ) :
    Finset (Finset (Finset V)) :=
  (rows V k).biUnion fun A => (univ \ A).image fun L => {A, mate L A}

theorem mem_pairs : P ∈ pairs V k ↔
    ∃ A ∈ rows V k, ∃ L ∉ A, {A, mate L A} = P := by
  simp only [pairs, mem_biUnion, mem_image, mem_sdiff, mem_univ, true_and]

variable [Module (ZMod 2) V]

/-- Semantic membership uses the full tests directly, in both directions. -/
theorem pairs_iff (m : Fintype.card V = 8) :
    P ∈ pairs V k ↔ ∃ A B L, Tests A B L ∧ A.card ≤ B.card ∧ A.card = k ∧ P = {A, B} := by
  constructor
  · intro h
    obtain ⟨A, ha, L, hl, rfl⟩ := mem_pairs.mp h
    have ht := tests_of_row m ha hl
    obtain ⟨hc, _, kind⟩ := mem_rows.mp ha
    have he := ht.sizes m
    have hk : k = 3 ∨ k = 4 := kind.imp_right And.left
    exact ⟨A, _, L, ht, by omega, hc, rfl⟩
  · rintro ⟨A, B, L, ht, ord, rfl, rfl⟩
    exact mem_pairs.mpr ⟨A, ht.first_row m ord, L, ht.target_out, by rw [← ht.mate_eq]⟩

theorem incident (m : Fintype.card V = 8) (ha : A ∈ rows V k) :
    (pairs V k).filter (fun P => A ∈ P) =
      (univ \ A).image (fun L => ({A, mate L A} : Finset (Finset V))) := by
  ext P
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨hp, hmem⟩
    obtain ⟨U, W, L, ht, _, _, rfl⟩ := (pairs_iff m).mp hp
    rcases mem_insert.mp hmem with e | e
    · subst A
      exact ⟨L, mem_sdiff.mpr ⟨mem_univ _, ht.target_out⟩, by rw [← ht.mate_eq]⟩
    · have he := mem_singleton.mp e
      subst A
      exact ⟨L, mem_sdiff.mpr ⟨mem_univ _, ht.swap.target_out⟩,
        by rw [← ht.swap.mate_eq, pair_comm]⟩
  · rintro ⟨L, hl, rfl⟩
    exact ⟨mem_pairs.mpr ⟨A, ha, L, (mem_sdiff.mp hl).2, rfl⟩, mem_insert_self _ _⟩

/-- For a fixed row different targets cannot name the same unordered pair.
This uses the unique missing sum, including when both rows coincide. -/
theorem target_injective (hf : free A) :
    Function.Injective (fun L => ({A, mate L A} : Finset (Finset V))) := by
  intro L M he
  dsimp only at he
  have h₁ : mate L A ∈ ({A, mate M A} : Finset (Finset V)) := by rw [← he]; simp
  have h₂ : mate M A ∈ ({A, mate L A} : Finset (Finset V)) := by rw [he]; simp
  simp only [mem_insert, mem_singleton] at h₁ h₂
  have eq : mate L A = mate M A := by
    rcases h₁ with h | h
    · exact h₂.elim (fun g => h.trans g.symm) Eq.symm
    · exact h
  have h := (unique_hole hf L L).mpr rfl
  rw [eq] at h
  exact (unique_hole hf M L).mp h

theorem degree (m : Fintype.card V = 8) (ha : A ∈ rows V k) :
    ((pairs V k).filter (fun P => A ∈ P)).card = 8 - k := by
  rw [incident m ha, card_image_of_injective _ (target_injective (row_free ha)),
    card_univ_sdiff, m, (mem_rows.mp ha).1]

theorem ordered_count (m : Fintype.card V = 8) (k : ℕ) :
    (∑ P ∈ pairs V k, ((rows V k).filter fun A => A ∈ P).card) =
      (rows V k).card * (8 - k) := by
  rw [← incidence (rows V k) (pairs V k) (fun A P => A ∈ P),
    sum_congr rfl (fun _ ha => degree m ha), sum_const, smul_eq_mul]

omit [Module (ZMod 2) V] in
theorem three_per_pair (m : Fintype.card V = 8) (hp : P ∈ pairs V 3) :
    ((rows V 3).filter fun A => A ∈ P).card = 1 := by
  obtain ⟨A, ha, L, hl, rfl⟩ := mem_pairs.mp hp
  have hb : (mate L A).card = 5 := by rw [mate_card m, (mem_three.mp ha).1]
  have hn : mate L A ∉ rows V 3 := fun h => (by omega : (5 : ℕ) ≠ 3)
    (hb.symm.trans (mem_three.mp h).1)
  have he : (rows V 3).filter (fun C => C ∈ ({A, mate L A} : Finset (Finset V))) = {A} := by
    ext C
    rw [mem_filter, mem_insert, mem_singleton, mem_singleton]
    constructor
    · rintro ⟨h, hc | hc⟩
      · exact hc
      · exact (hn (hc ▸ h)).elim
    · rintro rfl
      exact ⟨ha, Or.inl rfl⟩
  rw [he, card_singleton]

theorem three_five (m : Fintype.card V = 8) : (pairs V 3).card = 105 := by
  have h := ordered_count m 3
  rw [sum_congr rfl (fun _ hp => three_per_pair m hp), sum_const,
    smul_eq_mul, mul_one, three_count m] at h
  exact h

theorem four_per_pair (m : Fintype.card V = 8) (hp : P ∈ pairs V 4) :
    ((rows V 4).filter fun A => A ∈ P).card = P.card := by
  obtain ⟨A, ha, L, hl, rfl⟩ := mem_pairs.mp hp
  obtain ⟨hc, h0, hn⟩ := mem_four.mp ha
  have hb : mate L A ∈ rows V 4 := by
    refine mem_four.mpr ⟨by rw [mate_card m, hc], ?_, ?_⟩
    · rwa [mem_mate, add_zero]
    · rwa [mate_four_sum m hc hn]
  have hs : ({A, mate L A} : Finset (Finset V)) ⊆ rows V 4 :=
    insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩
  rw [filter_mem_eq_inter, inter_eq_right.mpr hs]

theorem diagonals (m : Fintype.card V = 8) :
    (pairs V 4).filter (fun P => P.card = 1) =
      (rows V 4).image (fun A => ({A} : Finset (Finset V))) := by
  ext P
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨hp, hc⟩
    obtain ⟨A, ha, L, _, rfl⟩ := mem_pairs.mp hp
    have he : A = mate L A := card_le_one.mp hc.le _ (by simp) _ (by simp)
    exact ⟨A, ha, by rw [← he, insert_eq_of_mem (mem_singleton_self _)]⟩
  · rintro ⟨A, ha, rfl⟩
    obtain ⟨hc, h0, hn⟩ := mem_four.mp ha
    have hout := four_shift_out hc hn h0
    rw [add_zero] at hout
    refine ⟨mem_pairs.mpr ⟨A, ha, _, hout, ?_⟩, card_singleton _⟩
    rw [(four_diagonal m h0 hc hn _).mpr rfl, insert_eq_of_mem (mem_singleton_self _)]

theorem diagonal_count (m : Fintype.card V = 8) :
    ((pairs V 4).filter (fun P => P.card = 1)).card = 28 := by
  rw [diagonals m, card_image_of_injective _ (fun _ _ h => singleton_inj.mp h), four_count m]

/-- Each unordered pair contributes two oriented incidences, except that
a diagonal contributes just one. Restoring the 28 diagonals gives 140. -/
theorem four_four (m : Fintype.card V = 8) : (pairs V 4).card = 70 := by
  have h := ordered_count m 4
  rw [sum_congr rfl (fun _ hp => four_per_pair m hp), four_count m] at h
  have hd := diagonal_count m
  rw [card_filter] at hd
  have hh : (∑ P ∈ pairs V 4, P.card) + (∑ P ∈ pairs V 4, if P.card = 1 then 1 else 0)
      = (pairs V 4).card * 2 := by
    rw [← sum_add_distrib]
    have he (P : Finset (Finset V)) (hp : P ∈ pairs V 4) :
        P.card + (if P.card = 1 then 1 else 0) = 2 := by
      obtain ⟨A, _, L, _, rfl⟩ := mem_pairs.mp hp
      rcases card_pair_eq_one_or_two (a := A) (b := mate L A) with hc | hc <;> simp [hc]
    rw [sum_congr rfl he, sum_const, smul_eq_mul]
  omega

end Primrose.Bounds.Eight
