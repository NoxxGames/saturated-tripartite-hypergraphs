module

public import Theorem2
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Section 7. Counting in saturated, unpadded charts

The offset lists can be arbitrary nonempty lists. In particular, there is no
normalization assumption at a singleton or anywhere else. A physical chart
has as many rows as group elements, with each column and symbol named once.
-/
namespace Primrose.Bounds
open Finset Ten

variable {I V : Type}

section Sums
variable [AddCommGroup V] [Fintype V]

/-- The offset sums obtainable on exactly the rows of T. -/
noncomputable def attainable (S : I → Finset V) (T : Finset I) : Finset V := by
  classical
  exact univ.filter (reach S T)

theorem mem_attainable {S : I → Finset V} {T : Finset I} {x : V} :
    x ∈ attainable S T ↔ reach S T x := by
  classical
  simp only [attainable, mem_filter, mem_univ, true_and]

/-- Distinct lists of choices may have equal sums. -/
theorem attainable_le_product (S : I → Finset V) (T : Finset I) :
    (attainable S T).card ≤ ∏ i ∈ T, (S i).card := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨_, _, ex⟩ := mem_attainable.mp hx
    obtain ⟨_, _, ey⟩ := mem_attainable.mp hy
    rw [sum_empty] at ex ey
    exact ex.symm.trans ey
  | @insert i T hi ih =>
    have sub : attainable S (insert i T) ⊆
        ((S i) ×ˢ (attainable S T)).image (fun p => p.1 + p.2) := by
      intro x hx
      obtain ⟨f, hf, rfl⟩ := mem_attainable.mp hx
      have hr : ∑ j ∈ T, f j ∈ attainable S T := by
        exact mem_attainable.mpr ⟨f, fun j hj => hf j (mem_insert_of_mem hj), rfl⟩
      exact mem_image.mpr ⟨(f i, ∑ j ∈ T, f j),
        mem_product.mpr ⟨hf i (mem_insert_self _ _), hr⟩, (sum_insert hi).symm⟩
    have hc := (card_le_card sub).trans card_image_le
    rw [card_product] at hc
    rw [prod_insert hi]
    exact hc.trans (Nat.mul_le_mul_left _ ih)

variable [DecidableEq I] {S : I → Finset V} {T : Finset I} {L : V} {i : I}

omit [Fintype V] in
/-- Deleting a row leaves exactly the reflections in L of its missing choices. -/
theorem erased_reach_iff (hs : saturated S T L) (hi : i ∈ T) (x : V) :
    reach S (T.erase i) x ↔ L - x ∉ S i := by
  constructor
  · intro hx h
    apply hs.1
    apply put_back hi h
    rwa [sub_sub_cancel]
  · intro h
    simpa only [sub_sub_cancel] using hs.2 i hi (L - x) h

theorem erased_card (hs : saturated S T L) (hi : i ∈ T) :
    (attainable S (T.erase i)).card = Fintype.card V - (S i).card := by
  classical
  have h : attainable S (T.erase i) = (univ \ S i).image (fun u => L - u) := by
    ext x
    rw [mem_attainable, erased_reach_iff hs hi, mem_image]
    constructor
    · intro hx
      exact ⟨L - x, mem_sdiff.mpr ⟨mem_univ _, hx⟩, sub_sub_cancel _ _⟩
    · rintro ⟨u, hu, rfl⟩
      rw [sub_sub_cancel]
      exact (mem_sdiff.mp hu).2
  rw [h, card_image_of_injective _ (fun _ _ he => sub_right_injective he), card_univ_sdiff]

/-- A row of size u requires m - u distinct sums from the remaining rows. -/
theorem row_bound (hs : saturated S T L) (hi : i ∈ T) :
    Fintype.card V ≤ (S i).card + ∏ j ∈ T.erase i, (S j).card := by
  have h := attainable_le_product S (T.erase i)
  rw [erased_card hs hi] at h
  omega

omit [Fintype V] in
theorem singleton_reach_iff (hs : saturated S T L) (hi : i ∈ T)
    (h1 : (S i).card = 1) (x : V) : reach S T x ↔ x ≠ L := by
  refine ⟨fun hr he => hs.1 (he ▸ hr), fun hx => ?_⟩
  obtain ⟨b, hb⟩ := card_eq_one.mp h1
  apply put_back hi (show b ∈ S i by simp [hb])
  have hmiss : L - (x - b) ∉ S i := by
    rw [hb, mem_singleton]
    intro h
    apply hx
    have e := sub_eq_iff_eq_add.mp h
    rw [add_comm, sub_add_cancel] at e
    exact e.symm
  exact (erased_reach_iff hs hi _).mpr hmiss

theorem singleton_sumset [DecidableEq V] (hs : saturated S T L) (hi : i ∈ T) (h1 : (S i).card = 1) :
    attainable S T = univ.erase L := by
  classical
  ext x
  simp only [mem_attainable, singleton_reach_iff hs hi h1, mem_erase, mem_univ, and_true]

end Sums

section Shift
variable [AddCommGroup V] [DecidableEq V] {S : I → Finset V} {a : I → V}

/-- Row i lists the actual differences aᵢ + δ, for δ in Sᵢ. -/
def actual (a : I → V) (S : I → Finset V) (i : I) : Finset V :=
  (S i).image (fun u => a i + u)

variable [DecidableEq I]

/-- Shift the actual differences in one row, keeping its offsets fixed. -/
def shift (a : I → V) (j : I) (c : V) : I → V := Function.update a j (a j + c)

theorem shift_lists (a : I → V) (S : I → Finset V) (j : I) (c : V) :
    actual (shift a j c) S j = (actual a S j).image (fun x => x + c) ∧
      ∀ k, k ≠ j → actual (shift a j c) S k = actual a S k := by
  constructor
  · simp only [actual, shift, Function.update_self, image_image, Function.comp_def]
    apply image_congr
    intro x _
    exact add_right_comm _ _ _
  · intro k hk
    simp only [actual, shift, Function.update_of_ne hk]

variable [Fintype I]
omit [DecidableEq I] in
theorem actual_reach_iff (a : I → V) (S : I → Finset V) (x : V) :
    reach (actual a S) univ x ↔ reach S univ (x - ∑ i, a i) := by
  constructor
  · rintro ⟨f, hf, hs⟩
    refine ⟨fun i => f i - a i, ?_, by rw [sum_sub_distrib, hs]⟩
    intro i hi
    obtain ⟨u, hu, eq⟩ := mem_image.mp (hf i hi)
    change f i - a i ∈ S i
    rw [← eq, add_sub_cancel_left]
    exact hu
  · rintro ⟨f, hf, hs⟩
    refine ⟨fun i => a i + f i, fun i hi => mem_image.mpr ⟨f i, hf i hi, rfl⟩, ?_⟩
    rw [sum_add_distrib, hs, add_sub_cancel]

omit [DecidableEq V] in
theorem shift_sum (a : I → V) (j : I) (c : V) :
    ∑ i, shift a j c i = c + ∑ i, a i := by
  rw [shift, sum_update_of_mem (mem_univ j), sdiff_singleton_eq_erase]
  conv_rhs => rw [← sum_erase_add _ a (mem_univ j)]
  abel

variable [Fintype V] {i : I}

/-- With any singleton present, the only omitted actual sum after shifting
any one row by c is c. The shifted row need not be the singleton. -/
theorem shifted_actual_sumset (side : Fintype.card I = Fintype.card V)
    (hs : physicalSaturated a S) (h1 : (S i).card = 1) (j : I) (c : V) :
    attainable (actual (shift a j c) S) univ = univ.erase c := by
  have sat := (Displacement.actual_saturation side).mp hs
  ext x
  rw [mem_attainable, actual_reach_iff, singleton_reach_iff sat (mem_univ i) h1,
    shift_sum, mem_erase, and_iff_left (mem_univ x), target, ne_eq, sub_eq_iff_eq_add]
  rw [show -(∑ i, a i) + (c + ∑ i, a i) = c by abel]

/-- The two unshifted sumsets in the observation in Section 7. -/
theorem singleton_sumsets (side : Fintype.card I = Fintype.card V)
    (hs : physicalSaturated a S) (h1 : (S i).card = 1) :
    attainable S univ = univ.erase (target a) ∧
      attainable (actual a S) univ = univ.erase 0 := by
  have sat := (Displacement.actual_saturation side).mp hs
  refine ⟨singleton_sumset sat (mem_univ i) h1, ?_⟩
  ext x
  rw [mem_attainable, actual_reach_iff, singleton_reach_iff sat (mem_univ i) h1,
    target, mem_erase, and_iff_left (mem_univ x), ne_eq, sub_eq_iff_eq_add, neg_add_cancel]

/-- The physical conclusion gives the two permutations in the shifted chart. -/
theorem shifted_matchable (side : Fintype.card I = Fintype.card V)
    (hs : physicalSaturated a S) (h1 : (S i).card = 1) (j : I) {c : V} (hc : c ≠ 0) :
    ∃ y z : I ≃ V, ∀ k, member (shift a j c) S k (y k) (z k) := by
  have hz : (0 : V) ∈ attainable (actual (shift a j c) S) univ := by
    rw [shifted_actual_sumset side hs h1]
    exact mem_erase.mpr ⟨Ne.symm hc, mem_univ _⟩
  have hr := (actual_reach_iff _ _ _).mp (mem_attainable.mp hz)
  rw [zero_sub] at hr
  obtain ⟨f, hf, he⟩ := hr
  obtain ⟨y, z, h⟩ := Displacement.realise side (shift a j c) f he
  refine ⟨y, z, fun k => ?_⟩
  rw [member, h]
  exact hf k (mem_univ k)

end Shift

section Sizes
variable {S : I → Finset V}

/-- The total number of list entries beyond one per row. -/
def excess [Fintype I] (S : I → Finset V) : ℕ := ∑ i, ((S i).card - 1)

theorem sum_sizes (hne : ∀ i, (S i).Nonempty) (T : Finset I) :
    (∑ i ∈ T, (S i).card) = T.card + ∑ i ∈ T, ((S i).card - 1) := by
  calc
    _ = ∑ i ∈ T, (1 + ((S i).card - 1)) := by
      refine sum_congr rfl fun i _ => ?_
      have := card_pos.mpr (hne i)
      omega
    _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]

/-- Discarding singleton factors does not change the product. -/
theorem prod_special (hne : ∀ i, (S i).Nonempty) (T : Finset I) :
    (∏ i ∈ special S T, (S i).card) = ∏ i ∈ T, (S i).card := by
  apply prod_filter_of_ne
  intro i _ h
  have := card_pos.mpr (hne i)
  omega

variable [Fintype I]

theorem sum_special (hne : ∀ i, (S i).Nonempty) :
    (∑ i ∈ special S univ, (S i).card) = (special S univ).card + excess S := by
  rw [sum_sizes hne]
  congr 1
  apply sum_filter_of_ne
  intro i _ h
  omega

theorem product_le_pow (S : I → Finset V) :
    (∏ i, (S i).card) ≤ 2 ^ excess S := by
  rw [excess, ← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => ?_
  have : (S i).card - 1 < 2 ^ ((S i).card - 1) := Nat.lt_two_pow_self
  omega

/-- The alternative case in Section 7, when every list has at least two entries. -/
theorem all_nonsingleton (h : ∀ i, 1 < (S i).card) :
    Fintype.card I ≤ excess S ∧ 2 ^ Fintype.card I ≤ ∏ i, (S i).card := by
  constructor
  · calc
      _ = ∑ _ : I, 1 := by simp
      _ ≤ excess S := by
        refine sum_le_sum fun i _ => ?_
        have := h i
        omega
  · calc
      _ = ∏ _ : I, (2 : ℕ) := by rw [prod_const, card_univ]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => h i

variable [AddCommGroup V] [Fintype V] {a : I → V}

theorem edge_count [DecidableEq V] (side : Fintype.card I = Fintype.card V)
    (a : I → V) (hne : ∀ i, (S i).Nonempty) :
    (edges a S).card = Fintype.card V ^ 2 + Fintype.card V * excess S := by
  rw [Ten.edges_card, sum_sizes hne, card_univ, side, mul_add, sq, excess]

variable [DecidableEq I]

/-- Both inequalities hold whether or not there is a singleton. -/
theorem product_bounds (side : Fintype.card I = Fintype.card V)
    (hne : ∀ i, (S i).Nonempty) (hs : physicalSaturated a S) :
    Fintype.card V - 1 ≤ ∏ i, (S i).card ∧ (∏ i, (S i).card) ≤ 2 ^ excess S := by
  classical
  refine ⟨?_, product_le_pow S⟩
  by_cases h : ∃ i, (S i).card = 1
  · obtain ⟨i, hi⟩ := h
    have hc := attainable_le_product S univ
    rw [singleton_sumset ((Displacement.actual_saturation side).mp hs) (mem_univ i) hi,
      card_erase_of_mem (mem_univ _), card_univ] at hc
    exact hc
  · have hall : ∀ i, 1 < (S i).card := by
      intro i
      have := card_pos.mpr (hne i)
      have hne1 : (S i).card ≠ 1 := fun he => h ⟨i, he⟩
      omega
    have hp := (all_nonsingleton hall).2
    rw [side] at hp
    exact (Nat.sub_le _ 1).trans (Nat.lt_two_pow_self.le.trans hp)

theorem clog_le_excess (side : Fintype.card I = Fintype.card V)
    (hne : ∀ i, (S i).Nonempty) (hs : physicalSaturated a S) :
    Nat.clog 2 (Fintype.card V - 1) ≤ excess S := by
  obtain ⟨hl, hu⟩ := product_bounds side hne hs
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (hl.trans hu)

/-- The ceiling is the exact natural base-two ceiling logarithm. -/
theorem physical_clog_bound [DecidableEq V] (side : Fintype.card I = Fintype.card V)
    (hne : ∀ i, (S i).Nonempty) (hs : physicalSaturated a S) :
    Fintype.card V ^ 2 + Fintype.card V * Nat.clog 2 (Fintype.card V - 1)
      ≤ (edges a S).card := by
  rw [edge_count side a hne]
  exact add_le_add le_rfl (Nat.mul_le_mul_left _ (clog_le_excess side hne hs))

end Sizes
end Primrose.Bounds
