module

public import Theorem2

@[expose] public section

/-! # Appendix B. Translation and the two possible small rows
All coordinates are named. Sums and spans are in the given binary space.
-/
namespace Primrose.Bounds.Eight
open Finset

variable {V : Type} [AddCommGroup V] [DecidableEq V]
variable {A B : Finset V} {L x : V}

/-- Missing from the actual pair sumset. -/
def hole (A B : Finset V) (x : V) : Prop :=
  ¬ ∃ a ∈ A, ∃ b ∈ B, a + b = x

def tr (x : V) (A : Finset V) : Finset V := A.image (fun a => x + a)

def free (A : Finset V) : Prop := ∀ p, (∀ a ∈ A, p + a ∈ A) → p = 0

theorem tr_card (x : V) (A : Finset V) : (tr x A).card = A.card :=
  card_image_of_injective _ (fun _ _ h => add_left_cancel h)

theorem tr_sum (x : V) (A : Finset V) :
    ∑ a ∈ tr x A, a = A.card • x + ∑ a ∈ A, a := by
  rw [tr, sum_image (fun _ _ _ _ h => add_left_cancel h), sum_add_distrib, sum_const]

theorem tr_eq_self {p : V} (h : ∀ a ∈ A, p + a ∈ A) : tr p A = A := by
  apply eq_of_subset_of_card_le _ (tr_card p A).ge
  exact image_subset_iff.mpr h

variable [Module (ZMod 2) V]

theorem mem_tr : x ∈ tr L A ↔ L + x ∈ A := by
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    rwa [xcancel]
  · exact fun h => mem_image.mpr ⟨_, h, xcancel _ _⟩

theorem tr_injective (ha : free A) (h : tr L A = tr x A) : L = x := by
  apply binary_eq_zero
  apply ha
  intro a hmem
  rw [add_assoc, ← mem_tr, h, mem_tr, xcancel]
  exact hmem

theorem triple_free (hc : A.card = 3) : free A := by
  intro p hp
  have h := tr_sum p A
  rw [tr_eq_self hp, hc, show 3 • p = p by
    rw [show (3 : ℕ) = 2 + 1 by decide, add_smul, two_smul, ZModModule.add_self,
      zero_add, one_smul]] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

theorem triple_gap (hc : A.card = 3) : (∑ a ∈ A, a) ∉ A := by
  intro h
  let x := ∑ a ∈ A, a
  have hx : x ∈ A := h
  have he : (A.erase x).card = 2 := by rw [card_erase_of_mem hx, hc]
  obtain ⟨a, b, hab, hs⟩ := card_eq_two.mp he
  have e : (∑ a ∈ A.erase x, a) = 0 := by
    have hsum := sum_erase_add A id hx
    change (∑ a ∈ A.erase x, a) + x = x at hsum
    exact add_right_cancel (hsum.trans (zero_add x).symm)
  rw [hs, sum_pair hab] at e
  exact hab (binary_eq_zero e)

theorem four_shift_out (hc : A.card = 4) (hn : (∑ a ∈ A, a) ≠ 0)
    {u : V} (hu : u ∈ A) : (∑ a ∈ A, a) + u ∉ A := by
  intro h
  have hne : (∑ a ∈ A, a) + u ≠ u :=
    fun e => hn (add_right_cancel (e.trans (zero_add _).symm))
  have he : (A.erase u).card = 3 := by rw [card_erase_of_mem hu, hc]
  apply triple_gap he
  have heq := sum_erase_add A id hu
  change (∑ a ∈ A.erase u, a) + u = ∑ a ∈ A, a at heq
  rw [← heq, xcancel'] at h hne
  exact mem_erase.mpr ⟨hne, h⟩

/-- An anchored four-set has trivial translation stabilizer exactly when
the sum of its four points is nonzero. -/
theorem four_free_iff (h0 : 0 ∈ A) (hc : A.card = 4) :
    free A ↔ (∑ a ∈ A, a) ≠ 0 := by
  have split (p : V) (hp0 : p ≠ 0) (hp : p ∈ A) :
      ∃ b c, b ≠ c ∧ b ≠ 0 ∧ b ≠ p ∧ A = {0, p, b, c} ∧
        (∑ a ∈ A, a) = (b + c) + p := by
    let T := A.erase 0
    have hpt : p ∈ T := mem_erase.mpr ⟨hp0, hp⟩
    have ct : (T.erase p).card = 2 := by
      rw [card_erase_of_mem hpt, show T = A.erase 0 from rfl, card_erase_of_mem h0, hc]
    obtain ⟨b, c, hbc, he⟩ := card_eq_two.mp ct
    have hb : b ∈ T.erase p := by simp [he]
    obtain ⟨hbp, hb'⟩ := mem_erase.mp hb
    refine ⟨b, c, hbc, (mem_erase.mp hb').1, hbp, ?_, ?_⟩
    · rw [← he, insert_erase hpt]
      exact (insert_erase h0).symm
    · have hs := sum_erase_add T id hpt
      rw [he, sum_pair hbc] at hs
      change b + c + p = ∑ a ∈ A.erase 0, a at hs
      rw [sum_erase _ (f := fun a : V => a) rfl] at hs
      exact hs.symm
  constructor
  · intro hf hz
    obtain ⟨p, hp, hp0⟩ := exists_mem_ne (by omega : 1 < A.card) (0 : V)
    obtain ⟨b, c, _, _, _, hA, hs⟩ := split p hp0 hp
    have ep : b + c = p := binary_eq_zero (hs.symm.trans hz)
    apply hp0
    apply hf
    rw [hA]
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with e | e | e | e <;> subst a
    · simp
    · simp [ZModModule.add_self]
    · rw [← ep, add_comm b c, xcancel']
      simp
    · rw [← ep, xcancel']
      simp
  · intro hn p hp
    by_contra hp0
    have hpa : p ∈ A := by simpa using hp 0 h0
    obtain ⟨b, c, _, hb0, hbp, hA, hs⟩ := split p hp0 hpa
    have ht := hp b (by simp [hA])
    rw [hA] at ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with e | e | e | e
    · exact hbp (binary_eq_zero e).symm
    · exact hb0 (add_left_cancel (e.trans (add_zero p).symm))
    · exact hp0 (add_right_cancel (e.trans (zero_add b).symm))
    · apply hn
      rw [hs, ← e, add_comm p b, xcancel, ZModModule.add_self]

variable [Fintype V]

def mate (L : V) (A : Finset V) : Finset V := univ \ tr L A

theorem mem_mate : x ∈ mate L A ↔ L + x ∉ A := by
  simp only [mate, mem_sdiff, mem_univ, mem_tr, true_and]

omit [Module (ZMod 2) V] in
theorem mate_card (m : Fintype.card V = 8) (L : V) (A : Finset V) :
    (mate L A).card = 8 - A.card := by rw [mate, card_univ_sdiff, tr_card, m]

theorem mate_twice (L : V) (A : Finset V) : mate L (mate L A) = A := by
  ext x
  simp only [mem_mate, xcancel, not_not]

theorem mate_tr (L : V) (A : Finset V) : tr L (mate L A) = univ \ A := by
  ext x
  simp only [mem_tr, mem_mate, xcancel, mem_sdiff, mem_univ, true_and]

omit [Module (ZMod 2) V] in
theorem tr_mate (L : V) (A : Finset V) : tr L A = univ \ mate L A := by
  ext x
  simp only [mate, mem_sdiff, mem_univ, true_and, not_not]

theorem hole_mate (A : Finset V) (L x : V) :
    hole A (mate L A) x ↔ tr x A = tr L A := by
  constructor
  · intro h
    refine eq_of_subset_of_card_le ?_ (by rw [tr_card, tr_card])
    refine image_subset_iff.mpr fun a ha => ?_
    by_contra hn
    apply h
    refine ⟨a, ha, x + a, mem_sdiff.mpr ⟨mem_univ _, hn⟩, ?_⟩
    rw [add_comm a, xcancel']
  · rintro he ⟨a, ha, b, hb, hsum⟩
    apply (mem_sdiff.mp hb).2
    rw [← he, mem_tr, ← hsum, xcancel']
    exact ha

theorem unique_hole (hf : free A) (L x : V) :
    hole A (mate L A) x ↔ x = L := by
  rw [hole_mate]
  exact ⟨tr_injective hf, fun e => by rw [e]⟩

theorem free_of_holes (h : ∀ x, hole A (mate L A) x ↔ x = L) : free A := by
  intro p hp
  have he : tr (L + p) A = tr L A := by
    refine eq_of_subset_of_card_le ?_ (by rw [tr_card, tr_card])
    refine image_subset_iff.mpr fun a ha => ?_
    rw [mem_tr, add_assoc, xcancel]
    exact hp a ha
  exact add_left_cancel (((h _).mp ((hole_mate _ _ _).mpr he)).trans (add_zero L).symm)

/-- Translating a four-set with nonzero sum by that sum gives its complement. -/
theorem four_complement (m : Fintype.card V = 8) (hc : A.card = 4)
    (hn : (∑ a ∈ A, a) ≠ 0) : tr (∑ a ∈ A, a) A = univ \ A := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr fun _ ha =>
      mem_sdiff.mpr ⟨mem_univ _, four_shift_out hc hn ha⟩
  · rw [card_univ_sdiff, tr_card, m, hc]

theorem four_mate (m : Fintype.card V = 8) (hc : A.card = 4)
    (hn : (∑ a ∈ A, a) ≠ 0) (L : V) :
    mate L A = tr (L + ∑ a ∈ A, a) A := by
  ext x
  have hx := congrArg (fun T : Finset V => L + x ∈ T) (four_complement m hc hn)
  change (L + x ∈ tr _ A) = (L + x ∈ univ \ A) at hx
  rw [mem_tr, mem_sdiff, and_iff_right (mem_univ _)] at hx
  rw [mem_mate, mem_tr, ← hx, add_comm L (∑ a ∈ A, a), add_assoc]

theorem mate_four_sum (m : Fintype.card V = 8) (hc : A.card = 4)
    (hn : (∑ a ∈ A, a) ≠ 0) (L : V) :
    (∑ b ∈ mate L A, b) = ∑ a ∈ A, a := by
  rw [four_mate m hc hn, tr_sum, hc, show (4 : ℕ) = 2 + 2 by decide, add_smul, two_smul,
    ZModModule.add_self, zero_add]

theorem four_diagonal (m : Fintype.card V = 8) (h0 : 0 ∈ A) (hc : A.card = 4)
    (hn : (∑ a ∈ A, a) ≠ 0) (L : V) :
    mate L A = A ↔ L = ∑ a ∈ A, a := by
  rw [four_mate m hc hn]
  constructor
  · intro h
    apply binary_eq_zero
    apply (four_free_iff h0 hc).mpr hn
    exact image_subset_iff.mp h.subset
  · intro h
    rw [h, ZModModule.add_self]
    simp [tr]

/-- The same sum is the only missing point of A+A. -/
theorem four_difference (m : Fintype.card V = 8) (h0 : 0 ∈ A) (hc : A.card = 4)
    (hn : (∑ a ∈ A, a) ≠ 0) (x : V) :
    hole A A x ↔ x = ∑ a ∈ A, a := by
  have h := unique_hole ((four_free_iff h0 hc).mpr hn) (∑ a ∈ A, a) x
  rwa [(four_diagonal m h0 hc hn _).mpr rfl] at h

/-- The tetrahedron spans the actual vector space. -/
theorem four_span (m : Fintype.card V = 8) (hc : A.card = 4)
    (hn : (∑ a ∈ A, a) ≠ 0) (x : V) : x ∈ lin A := by
  by_cases hx : x ∈ A
  · exact Submodule.subset_span hx
  have h : x ∈ tr (∑ a ∈ A, a) A := by
    rw [four_complement m hc hn]
    exact mem_sdiff.mpr ⟨mem_univ _, hx⟩
  obtain ⟨a, ha, rfl⟩ := mem_image.mp h
  exact (lin A).add_mem ((lin A).sum_mem (fun _ ht => Submodule.subset_span ht))
    (Submodule.subset_span ha)

theorem five_span (m : Fintype.card V = 8) (hc : A.card = 5) (x : V) : x ∈ lin A := by
  by_contra hn
  have hs : tr x A ⊆ univ \ A := by
    refine image_subset_iff.mpr fun a ha => mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro ht
    have hx := (lin A).add_mem (Submodule.subset_span ht) (Submodule.subset_span ha)
    rw [xcancel'] at hx
    exact hn hx
  have hc' := card_le_card hs
  rw [tr_card, card_univ_sdiff, hc, m] at hc'
  omega

end Primrose.Bounds.Eight
