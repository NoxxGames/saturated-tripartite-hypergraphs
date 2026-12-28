module

public import SharpCyclic

@[expose] public section

/-! Uniform residual obstruction in the sharpness paragraph of
residual-boundaries.tex. Every surviving even row has an allowed
even-even edge. Every nonnegative simultaneous solution vanishes there. -/
namespace Primrose.Sharp.Cyclic
open Finset Ten

variable {r : ℕ} {X Y Z : Finset (Side r)}

theorem neutral_iff (i j k : Side r) :
    member (base r) (neutral r) i j k ↔ k - j = base r i := by
  simp [member, neutral, offset, sub_eq_zero]

theorem legal_subset (y z : Side r ≃ Side r) (hd : ∀ i, z i - y i = base r i)
    (T : Finset (Side r)) : legal (base r) (neutral r) T y z :=
  ⟨y.injective.injOn, z.injective.injOn, fun i _ => (neutral_iff ..).mpr (hd i)⟩

theorem pin_parities (y z : Side r ≃ Side r) (hd : ∀ i, z i - y i = base r i)
    {i : Side r} (hi : i ∈ pins y z) :
    parity r (base r i) = 0 ∧ parity r (y i) = 0 ∧ parity r (z i) = 0 := by
  obtain ⟨hy, hz⟩ := (mem_filter.mp hi).2
  exact ⟨by rw [← hd, map_sub, hy, hz, sub_zero], hy, hz⟩

structure Counts (r : ℕ) (X Y Z : Finset (Side r)) : Prop where
  even : (evenRows X).card = r
  odd : (oddRows X).card = 2 * r + 2
  col : (evens Y).card = r + 1
  symb : (evens Z).card = r + 1

private theorem remainder_count (p : Side r → Prop) [DecidablePred p]
    (T : Finset (Side r)) (ht : ∀ i ∈ T, p i) :
    ((univ \ T).filter p).card = (univ.filter p).card - T.card := by
  have eq : (univ \ T).filter p = (univ.filter p) \ T := by
    ext i
    simp [and_comm]
  rw [eq, card_sdiff_of_subset]
  exact fun i hi => mem_filter.mpr ⟨mem_univ _, ht i hi⟩

theorem residual_counts (y z : Side r ≃ Side r) (hd : ∀ i, z i - y i = base r i) :
    Counts r (univ \ pins y z) (univ \ (pins y z).image y) (univ \ (pins y z).image z) := by
  have hp := pins_card y z hd
  have hrow : (evenRows (univ \ pins y z)).card = r := by
    have h : (evenRows (univ \ pins y z)).card =
        (evenRows (univ : Finset (Side r))).card - (pins y z).card :=
      remainder_count (fun i => parity r (base r i) = 0) _ (fun _ hi => (pin_parities y z hd hi).1)
    rw [h, evenRows_card, hp]
    omega
  have hc (e : Side r ≃ Side r) (he : ∀ i ∈ pins y z, parity r (e i) = 0) :
      (evens (univ \ (pins y z).image e)).card = r + 1 := by
    have h : (evens (univ \ (pins y z).image e)).card =
        (evens (univ : Finset (Side r))).card - ((pins y z).image e).card := by
      apply remainder_count
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact he i hi
    rw [h, evens_card, card_image_of_injective _ e.injective, hp]
    omega
  refine ⟨hrow, ?_, hc y (fun _ hi => (pin_parities y z hd hi).2.1),
    hc z (fun _ hi => (pin_parities y z hd hi).2.2)⟩
  have h : (evenRows (univ \ pins y z)).card + (oddRows (univ \ pins y z)).card =
      (univ \ pins y z).card :=
    card_filter_add_card_filter_not (fun i => parity r (base r i) = 0)
  rw [hrow, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, hp] at h
  omega

/-- Translate the surviving even columns inside the even subgroup of size 2r+1. -/
theorem Counts.meets (h : Counts r X Y Z) {i : Side r} (hi : i ∈ evenRows X) :
    ∃ j ∈ evens Y, ∃ k ∈ evens Z, member (base r) (neutral r) i j k := by
  let shift := fun j => base r i + j
  let A := (evens Y).image shift
  have ha : A.card = r + 1 :=
    (card_image_of_injective _ (show Function.Injective shift from
      fun _ _ e => add_left_cancel e)).trans h.col
  have sub : A ∪ evens Z ⊆ evens (univ : Finset (Side r)) := by
    intro k hk
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hk with hA | hZ
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hA
      rw [show shift j = base r i + j from rfl, map_add,
          (mem_filter.mp hi).2, (mem_filter.mp hj).2, add_zero]
    · exact (mem_filter.mp hZ).2
  have bound := card_le_card sub
  rw [evens_card] at bound
  have eq := card_union_add_card_inter A (evens Z)
  rw [ha, h.symb] at eq
  obtain ⟨k, hk⟩ := card_pos.mp (show 0 < (A ∩ evens Z).card by omega)
  obtain ⟨hkA, hkZ⟩ := mem_inter.mp hk
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hkA
  exact ⟨j, hj, shift j, hkZ, (neutral_iff ..).mpr (add_sub_cancel_right _ _)⟩

/-- All even-even triples have weight zero, including every allowed one.
The sign of the row potential subtracts the demand on odd rows. -/
theorem Counts.forced_zero (h : Counts r X Y Z)
    {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {w : Side r → Side r → Side r → K}
    (hw : UnitOn X Y Z (member (base r) (neutral r)) w)
    {i j k : Side r} (hi : i ∈ X) (hj : j ∈ evens Y) (hk : k ∈ evens Z) :
    w i j k = 0 := by
  let f := fun a => -(if parity r (base r a) ≠ 0 then (1 : K) else 0)
  let g := fun b => if parity r b = 0 then (1 : K) else 0
  have balance : (∑ a ∈ X, f a) + (∑ b ∈ Y, g b) + ∑ c ∈ Z, g c = 0 := by
    simp only [f, g, sum_neg_distrib, sum_boole]
    change -((oddRows X).card : K) + ((evens Y).card : K) + ((evens Z).card : K) = 0
    rw [h.odd, h.col, h.symb, show 2*r + 2 = (r+1) + (r+1) by omega, Nat.cast_add]
    abel
  apply hw.forced_zero f g g balance _ hi (mem_filter.mp hj).1 (mem_filter.mp hk).1
  · simp only [f, g, (mem_filter.mp hj).2, (mem_filter.mp hk).2, ite_true]
    split <;> simp
  intro a _ b _ c _ he
  have hp := parity_count a b c ((neutral_iff ..).mp he)
  have hp' := congrArg (Nat.cast : ℕ → K) hp
  simp only [Nat.cast_add, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero] at hp'
  unfold f g
  rw [add_assoc, hp', neg_add_cancel_left]
  exact Nat.cast_nonneg _

theorem Counts.no_positive (h : Counts r X Y Z) (hr : 1 ≤ r) :
    ¬ fractional true (base r) (neutral r) X Y Z := by
  rintro ⟨w, hs, row, col, symb⟩
  have hw : UnitOn X Y Z (member (base r) (neutral r)) w :=
    ⟨fun a ha b hb c hc => ⟨(hs a ha b hb c hc).1, (hs a ha b hb c hc).2.1⟩,
      row, col, symb⟩
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (evenRows X).card by rw [h.even]; exact hr)
  obtain ⟨j, hj, k, hk, he⟩ := h.meets hi
  have hi' := (mem_filter.mp hi).1
  have pos := (hs i hi' j (mem_filter.mp hj).1 k (mem_filter.mp hk).1).2.2 rfl he
  exact pos.ne' (h.forced_zero hw hi' hj hk)

/-- The two full permutations both extend the specified legal pins and restrict
to a perfect matching on the residual box. The image equalities give surjectivity
onto the two surviving parts. The same pins obstruct strict positivity. -/
structure Witness (r : ℕ) (T : Finset (Side r)) (y z : Side r ≃ Side r) : Prop where
  order : Fintype.card (Side r) = 4 * r + 2
  near : ∃ (e : Side r ≃ Side r) (b : Side r), ∀ i, i ≠ b → base r i = e i
  onlyNeutral : ∀ i, neutral r i = {0}
  budget : Damage.budget (Damage.empty : Side r → Side r → Side r → Prop) 0
  full : ∀ i, z i - y i = base r i
  chosen : T = pins y z
  size : T.card = r
  pinned : legal (base r) (neutral r) T y z
  residual : legal (base r) (neutral r) (univ \ T) y z
  coversY : (univ \ T).image y = univ \ T.image y
  coversZ : (univ \ T).image z = univ \ T.image z
  counts : Counts r (univ \ T) (univ \ T.image y) (univ \ T.image z)
  feasible : fractional false (base r) (neutral r) (univ \ T) (univ \ T.image y) (univ \ T.image z)
  obstruction :
    ¬ fractional true (base r) (neutral r) (univ \ T) (univ \ T.image y) (univ \ T.image z)
  damage : ¬ Damage.positive (base r) (neutral r) T y z Damage.empty

theorem of_matching (hr : 1 ≤ r) (y z : Side r ≃ Side r) (hd : ∀ i, z i - y i = base r i) :
    Witness r (pins y z) y z := by
  let T := pins y z
  have hy := matching_residue y T
  have hz := matching_residue z T
  have hleg := legal_subset y z hd (univ \ T)
  have hw := matching_unit (E := member (base r) (neutral r)) y z hy hz hleg.2.2
  have hc := residual_counts y z hd
  have hno := hc.no_positive hr
  refine ⟨ZMod.card _, ⟨Equiv.refl _, 0, base_other r⟩, fun _ => rfl, Damage.zero_budget,
    hd, rfl, pins_card y z hd, legal_subset y z hd T, hleg, hy, hz, hc,
    ⟨matching y z, ?_, hw.row, hw.col, hw.symb⟩, hno,
    fun h => hno (Damage.zero_positive _ _ _ _ _ h)⟩
  intro i hi j hj k hk
  have hs := hw.support i hi j hj k hk
  exact ⟨hs.1, hs.2, by simp⟩

/-- Sharpness for each positive r, at u = 0 and m = 4r + 2. -/
theorem uniform (r : ℕ) (hr : 1 ≤ r) :
    ∃ (T : Finset (Side r)) (y z : Side r ≃ Side r), Witness r T y z := by
  obtain ⟨y, z, hd⟩ := hall_matching r
  exact ⟨pins y z, y, z, of_matching hr y z hd⟩

theorem not_positiveThrough (r : ℕ) (hr : 1 ≤ r) :
    ¬ positiveThrough (base r) (neutral r) r := by
  obtain ⟨T, y, z, h⟩ := uniform r hr
  exact fun hp => h.obstruction (hp T h.size.le y z h.pinned)

end Primrose.Sharp.Cyclic
