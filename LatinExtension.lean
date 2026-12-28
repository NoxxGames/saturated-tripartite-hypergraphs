module

public import LatinPositive

@[expose] public section

/-! # Page 3. Maximal extension retaining the two certificates

The Latin square with a triplex and no transversal is supplied as data.
No sparsity or positive-depth claim about the resulting extension is made.
-/
namespace Primrose.Bounds.Latin
open Finset Classical
variable {I : Type} [Fintype I] {L H P : I → I → I → Prop}

/-- Choose a support of maximum size among all unmatchable supersets of L.
Each permitted single insertion in this fixed host then yields a matching. -/
theorem saturated_superset (hn : ¬ ∃ y z : I ≃ I, ∀ i, L i (y i) (z i)) :
    ∃ H : I → I → I → Prop, (∀ i j k, L i j k → H i j k) ∧ Host.sat H := by
  let U : Finset (I × I × I) := univ
  let valid := fun E : Finset (I × I × I) =>
    (∀ i j k, L i j k → (i, j, k) ∈ E) ∧
    ¬ ∃ y z : I ≃ I, ∀ i, (i, y i, z i) ∈ E
  let family := U.powerset.filter valid
  have mem (E : Finset (I × I × I)) : E ∈ family ↔ valid E := by
    simp [family, U]
  have hL : Host.edges L ∈ family := by
    rw [mem]
    refine ⟨fun i j k h => by simpa [Host.edges] using h, ?_⟩
    rintro ⟨y, z, h⟩
    exact hn ⟨y, z, fun i => by simpa [Host.edges] using h i⟩
  obtain ⟨E, hE, hmax⟩ := exists_max_image family Finset.card ⟨_, hL⟩
  obtain ⟨sub, bad⟩ := (mem E).mp hE
  refine ⟨fun i j k => (i, j, k) ∈ E, sub, bad, ?_⟩
  intro i j k hmiss
  by_contra hf
  have next : insert (i, j, k) E ∈ family := by
    rw [mem]
    refine ⟨fun a b c h => mem_insert_of_mem (sub a b c h), ?_⟩
    rintro ⟨y, z, hw⟩
    apply hf
    refine ⟨y, z, fun a => ?_⟩
    rcases mem_insert.mp (hw a) with eq | old
    · exact Or.inr (by simpa only [Prod.mk.injEq] using eq)
    · exact Or.inl old
  have h := hmax _ next
  rw [card_insert_of_notMem hmiss] at h
  exact Nat.not_succ_le_self _ h

/-- Both margin certificates and complete pair shadows imply the base test. -/
theorem passes_zero [DecidableEq I] (hc : Host.complete H)
    (hs : Host.signed H ∅ id id) (hp : Host.fractional true H univ univ univ) :
    Host.passes H 0 := by
  have hf : Host.fractional false H univ univ univ := by
    obtain ⟨w, hw, hr⟩ := hp
    refine ⟨w, ?_, hr⟩
    intro i hi j hj k hk
    obtain ⟨h₁, h₂, _⟩ := hw i hi j hj k hk
    exact ⟨h₁, h₂, by simp⟩
  have pairs : Host.pairTests H univ univ univ := by
    refine ⟨⟨Equiv.refl _, ?_⟩, ⟨Equiv.refl _, ?_⟩, ⟨Equiv.refl _, ?_⟩⟩
    · intro i
      obtain ⟨k, h⟩ := hc.1 i i
      exact ⟨k, mem_univ _, h⟩
    · intro i
      obtain ⟨j, h⟩ := hc.2.1 i i
      exact ⟨j, mem_univ _, h⟩
    · intro j
      obtain ⟨i, h⟩ := hc.2.2 j j
      exact ⟨i, mem_univ _, h⟩
  rw [Host.passes, Host.test]
  simp only [image_empty, sdiff_empty]
  exact ⟨hs, hf, pairs⟩

/-- The deduction from the externally supplied Latin square and triplex.
The first conclusions concern L itself. The same margin properties then
hold simultaneously on a single saturated NO extension in the same host. -/
theorem triplex_extension [DecidableEq I] (hL : square L) (hp : triplex L P)
    (hn : ¬ ∃ y z : I ≃ I, ∀ i, L i (y i) (z i)) :
    (Host.edges L).card = Fintype.card I ^ 2 ∧ Host.complete L ∧
    Host.signed L ∅ id id ∧ Host.fractional true L univ univ univ ∧ Host.passes L 0 ∧
    ∃ H : I → I → I → Prop, (∀ i j k, L i j k → H i j k) ∧ Host.sat H ∧
      Host.complete H ∧ Host.signed H ∅ id id ∧ Host.fractional true H univ univ univ ∧
      Host.passes H 0 := by
  have : Nonempty I := by
    by_contra he
    exact hn ⟨Equiv.refl _, Equiv.refl _, fun i => False.elim (he ⟨i⟩)⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨k, he⟩ := (hL.1 i i).exists
  have hc := complete hL
  have hs := signed_unit hL hp he
  have hf := uniform hL
  obtain ⟨H, sub, sat⟩ := saturated_superset hn
  have hc' : Host.complete H := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b
      obtain ⟨c, h⟩ := hc.1 a b
      exact ⟨c, sub _ _ _ h⟩
    · intro a c
      obtain ⟨b, h⟩ := hc.2.1 a c
      exact ⟨b, sub _ _ _ h⟩
    · intro b c
      obtain ⟨a, h⟩ := hc.2.2 b c
      exact ⟨a, sub _ _ _ h⟩
  have hs' := signed_mono sub hs
  have hf' := positive_extension hL sub
  exact ⟨edges_count hL, hc, hs, hf, passes_zero hc hs hf,
    H, sub, sat, hc', hs', hf', passes_zero hc' hs' hf'⟩

end Primrose.Bounds.Latin
