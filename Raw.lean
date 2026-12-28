module

public import Physical

@[expose] public section

/-! Unnormalized displacements and empty rows.
A baseline shift changes the offset labels but never a physical triple.
All comparisons here are on the actual board; in particular, equality of
the score of a formal sumset is not substituted for strategic acceptance.
-/
namespace Primrose
open Finset Module
namespace Ten

variable {I V : Type} [AddCommGroup V] [DecidableEq V]
variable {a a' : I → V} {S S' : I → Finset V}

/-- An arbitrary row-wise translate of the original allowances. -/
def rebase (S : I → Finset V) (u : I → V) (i : I) : Finset V :=
  (S i).image (fun d => d - u i)

/-- The same incidence predicate, with every row and both other names fixed. -/
def Same (a : I → V) (S : I → Finset V) (a' : I → V) (S' : I → Finset V) : Prop :=
  ∀ i b c, member a S i b c ↔ member a' S' i b c

theorem rebase_same (a : I → V) (S : I → Finset V) (u : I → V) :
    Same a S (a+u) (rebase S u) := by
  intro i b c
  simp only [member, offset, rebase, Pi.add_apply, sub_add_eq_sub_sub, mem_image]
  constructor
  · exact fun hv => ⟨_,hv,rfl⟩
  · rintro ⟨v,hv,he⟩
    exact (sub_left_injective he) ▸ hv

theorem rebase_card (S : I → Finset V) (u : I → V) (i : I) :
    (rebase S u i).card = (S i).card := by
  exact card_image_of_injective _ (fun _ _ h => sub_left_injective h)

theorem rebase_zero {u : I → V} (h : ∀ i, u i ∈ S i) (i : I) :
    0 ∈ rebase S u i :=
  mem_image.mpr ⟨u i,h i,sub_self _⟩

theorem normalize (a : I → V) (h : ∀ i, (S i).Nonempty) :
    ∃ u : I → V, (∀ i, 0 ∈ rebase S u i) ∧ Same a S (a+u) (rebase S u) := by
  choose u hu using h
  exact ⟨u,rebase_zero hu,rebase_same _ _ _⟩

namespace Same
variable (h : Same a S a' S')
include h

omit [DecidableEq V] in
theorem offset_mem (i : I) (b c : V) : offset a i b c ∈ S i ↔ offset a' i b c ∈ S' i :=
  h i b c

omit [DecidableEq V] in
theorem saturation : physicalSaturated a S ↔ physicalSaturated a' S' := by
  simp only [physicalSaturated, h.offset_mem]

omit [DecidableEq V] in
theorem no : (¬ ∃ y z : I ≃ V, ∀ i, member a S i (y i) (z i)) ↔
    (¬ ∃ y z : I ≃ V, ∀ i, member a' S' i (y i) (z i)) := by
  unfold Same at h
  simp only [h]

omit [DecidableEq V] in
theorem legal_iff (T : Finset I) (y z : I → V) : legal a S T y z ↔ legal a' S' T y z := by
  simp only [legal,h.offset_mem]

omit [DecidableEq V] in
theorem completePairs_iff : completePairs a S ↔ completePairs a' S' := by
  unfold Same at h
  simp only [completePairs,h]

omit [DecidableEq V] in
theorem fractional_iff (strict : Bool) (X : Finset I) (Y Z : Finset V) :
    fractional strict a S X Y Z ↔ fractional strict a' S' X Y Z := by
  unfold Same at h
  simp only [fractional,h]

omit [DecidableEq V] in
theorem pairTests_iff (X : Finset I) (Y Z : Finset V) :
    pairTests a S X Y Z ↔ pairTests a' S' X Y Z := by
  unfold Same at h
  simp only [pairTests,h]

variable [DecidableEq I] [Fintype I] [Fintype V]

omit [DecidableEq I] in
theorem edges_eq : edges a S = edges a' S' := by
  ext p
  simp only [edges,mem_filter,h.offset_mem]

theorem signed_iff (T : Finset I) (y z : I → V) :
    signed a S T y z ↔ signed a' S' T y z := by
  simp only [signed,h.offset_mem]

theorem allSigned_iff (k : ℕ) : allSigned a S k ↔ allSigned a' S' k := by
  simp only [allSigned,h.signed_iff,h.legal_iff]

theorem positiveThrough_iff (k : ℕ) :
    positiveThrough a S k ↔ positiveThrough a' S' k := by
  simp only [positiveThrough,h.fractional_iff,h.legal_iff]

theorem basic_iff (T : Finset I) (y z : I → V) :
    basic a S T y z ↔ basic a' S' T y z := by
  simp only [basic,h.signed_iff,h.fractional_iff,h.pairTests_iff]

theorem test_iff (k : ℕ) (T : Finset I) (y z : I → V) :
    test a S k T y z ↔ test a' S' k T y z := by
  induction k generalizing T y z with
  | zero => exact h.basic_iff T y z
  | succ k ih =>
    unfold Same at h
    simp only [test,h,ih]

theorem accepts_iff (k : ℕ) : accepts a S k ↔ accepts a' S' k :=
  h.test_iff k _ _ _

end Same

variable [DecidableEq I] [Fintype I] [Fintype V]

theorem nonempty_of_signed {y z : I → V} (h : signed a S ∅ y z) (i : I) :
    (S i).Nonempty := by
  obtain ⟨w,hw,hr,_,_⟩ := h
  by_contra hbad
  have hzero : ∀ b c, w i b c = 0 := by
    intro b c
    by_contra hn
    exact hbad ⟨_,(hw i b c hn).2.2.2⟩
  have hi := hr i
  simp [hzero] at hi

/-- The zero-level row margin or a first move rules out any empty row. -/
theorem nonempty_of_accepts {k : ℕ} (h : accepts a S k) (i : I) : (S i).Nonempty := by
  unfold accepts at h
  cases k with
  | zero => exact nonempty_of_signed (y := fun _ => 0) (z := fun _ => 0) h.1 i
  | succ k =>
    rw [test] at h
    obtain ⟨x,y,_,_,_,he,_⟩ := h.1 i (notMem_empty _)
    exact ⟨_,he⟩

theorem nonempty_of_allSigned_zero (h : allSigned a S 0) :
    ∀ i, (S i).Nonempty :=
  nonempty_of_signed (h ∅ rfl (fun _ => 0) (fun _ => 0) (by simp [legal]))

end Ten

open Ten
variable {I V : Type} [DecidableEq I] [Fintype I] [AddCommGroup V] [DecidableEq V]
  [Fintype V] [Module (ZMod 2) V] {a : I → V} {S : I → Finset V}

/-- Rejection for every displacement input, including empty allowance lists.
The proof works even below the stated range of Theorem 2. -/
theorem raw_rejection (m : Fintype.card I = Fintype.card V) (_hd : 2 ≤ finrank (ZMod 2) V)
    (hno : ¬ ∃ y z : I ≃ V, ∀ i, member a S i (y i) (z i)) :
    ¬ accepts a S (finrank (ZMod 2) V - 1) := by
  intro ht
  obtain ⟨u,hz,hs⟩ := Ten.normalize a (nonempty_of_accepts ht)
  exact rejection m hz (hs.no.mp hno) ((hs.accepts_iff _).mp ht)

theorem raw_strategic_physical_lower (m : Fintype.card I = Fintype.card V)
    (hd : 2 ≤ finrank (ZMod 2) V) (hs : physicalSaturated a S)
    (ht : accepts a S (finrank (ZMod 2) V - 2)) :
    Fintype.card V * (Fintype.card V + strategicExcess (finrank (ZMod 2) V)) ≤
      (edges a S).card := by
  obtain ⟨u,hz,same⟩ := Ten.normalize a (nonempty_of_accepts ht)
  rw [same.edges_eq]
  exact strategic_physical_lower m hz hd (same.saturation.mp hs) ((same.accepts_iff _).mp ht)

theorem raw_universal_physical_lower (m : Fintype.card I = Fintype.card V)
    (hs : physicalSaturated a S) (hh : ∀ k ≤ finrank (ZMod 2) V - 2, allSigned a S k) :
    Fintype.card V * (Fintype.card V + finrank (ZMod 2) V * (finrank (ZMod 2) V - 1))
      ≤ (edges a S).card := by
  obtain ⟨u,hz,same⟩ := Ten.normalize a (nonempty_of_allSigned_zero (hh 0 (Nat.zero_le _)))
  rw [same.edges_eq]
  exact universal_physical_lower m hz (same.saturation.mp hs)
    (fun k hk => (same.allSigned_iff k).mp (hh k hk))

end Primrose
