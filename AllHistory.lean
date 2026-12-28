module

public import Small
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Attainment on the all-history side of Theorem 2

Use d-1 rows with all basis vectors and zero, and only zero on all other
rows. The target is the sum of the entire basis. The construction and
bounds are independent of any particular physical ordering of the rows.
-/

namespace Primrose
open Finset Module

variable {I V : Type} [DecidableEq I] [AddCommGroup V]

namespace Ten

/-- Place distinct values on distinct available rows and fill every unused row
with zero. No characteristic, choice of basis, or dimension hypothesis is needed. -/
theorem reach_distinct {S : I → Finset V} {s a : Finset I} {D : Finset V}
    (ha : a ⊆ s) (hsize : D.card ≤ a.card)
    (hz : ∀ i ∈ s, 0 ∈ S i) (hm : ∀ i ∈ a, D ⊆ S i) :
    reach S s (∑ v ∈ D, v) := by
  classical
  obtain ⟨q, hq, hcard⟩ := exists_subset_card_eq hsize
  let e : ↥q ≃ ↥D := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hcard)
  let f : I → V := fun i => if hi : i ∈ q then (e ⟨i,hi⟩).val else 0
  refine ⟨f, ?_, ?_⟩
  · intro i hi
    change (if h : i ∈ q then (e ⟨i,h⟩).val else 0) ∈ S i
    split
    · exact hm _ (hq ‹i ∈ q›) (Subtype.property _)
    · exact hz _ hi
  · calc
      ∑ i ∈ s, f i = ∑ i ∈ q, f i :=
        (sum_subset (hq.trans ha) (fun j _ hj => by simp [f,hj])).symm
      _ = ∑ v ∈ D, v := by
        apply sum_bij (fun i hi => (e ⟨i,hi⟩).val)
        · exact fun _ _ => Subtype.property _
        · intro i hi j hj he
          exact congrArg Subtype.val (e.injective (Subtype.ext he))
        · intro v hv
          exact ⟨(e.symm ⟨v,hv⟩).val, (e.symm ⟨v,hv⟩).property,
            congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)⟩
        · intro i hi
          simp [f,hi]

variable [Module (ZMod 2) V] [DecidableEq V] {d : ℕ}

/-- The set of nonzero switches in a full row. -/
noncomputable def switches (b : Basis (Fin d) (ZMod 2) V) : Finset V := univ.image b

theorem switches_card (b : Basis (Fin d) (ZMod 2) V) : (switches b).card = d := by
  rw [switches, card_image_of_injective _ b.injective, card_univ, Fintype.card_fin]

theorem switches_ne (b : Basis (Fin d) (ZMod 2) V) : 0 ∉ switches b := by
  intro h
  obtain ⟨i,_,he⟩ := mem_image.mp h
  exact b.ne_zero i he

theorem switches_span (b : Basis (Fin d) (ZMod 2) V) : lin (switches b) = ⊤ := by
  rw [lin, switches, coe_image, coe_univ, Set.image_univ, b.span_eq]

theorem total_coord (b : Basis (Fin d) (ZMod 2) V) (k : Fin d) :
    b.coord k (∑ v ∈ switches b, v) = 1 := by
  rw [switches, sum_image b.injective.injOn, map_sum]
  simp [Basis.coord_apply]

theorem total_ne (b : Basis (Fin d) (ZMod 2) V) (hd : 2 ≤ d) :
    ∑ v ∈ switches b, v ≠ 0 := by
  intro h
  have hc := total_coord b ⟨0, by omega⟩
  rw [h, map_zero] at hc
  exact zero_ne_one hc

theorem single_ne_total (b : Basis (Fin d) (ZMod 2) V) (hd : 2 ≤ d) :
    ∃ u ∈ switches b, u ≠ 0 ∧ u ≠ ∑ v ∈ switches b, v := by
  let i : Fin d := ⟨0, by omega⟩
  let k : Fin d := ⟨1, by omega⟩
  have ne : i ≠ k := by intro he; have hh := congrArg Fin.val he; exact Nat.zero_ne_one hh
  refine ⟨b i, mem_image.mpr ⟨i, mem_univ i, rfl⟩, b.ne_zero _, ?_⟩
  intro h
  have hc := total_coord b k
  rw [← h, Basis.coord_apply, b.repr_self_apply, ite_eq_right ne] at hc
  exact zero_ne_one hc

/-- Exactly the active rows get the d basis switches. -/
def basisRows (A : Finset I) (B : Finset V) (i : I) : Finset V :=
  if i ∈ A then insert 0 B else {0}

omit [Module (ZMod 2) V] in
theorem basisRows_zero (A : Finset I) (B : Finset V) (i : I) :
    0 ∈ basisRows A B i := by
  unfold basisRows
  split <;> simp

omit [Module (ZMod 2) V] in
theorem from_basisRows {A : Finset I} {B : Finset V} {i : I} {x : V}
    (hi : i ∈ A) (hx : x ∈ B) : x ∈ basisRows A B i := by
  rw [basisRows, ite_eq_left hi]
  exact mem_insert_of_mem hx

variable [Fintype I]

theorem basisRows_sum (A : Finset I) (b : Basis (Fin d) (ZMod 2) V) :
    (∑ i, (basisRows A (switches b) i).card) = Fintype.card I + A.card * d := by
  calc
    _ = ∑ i : I, (1 + if i ∈ A then d else 0) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i ∈ A
      · rw [basisRows, ite_eq_left h, ite_eq_left h, card_insert_of_notMem (switches_ne b),
          switches_card, Nat.add_comm]
      · simp [basisRows,h]
    _ = _ := by rw [sum_add_distrib, sum_ite_mem, univ_inter]; simp

/-- A choice of at most one switch per active row misses a coordinate. -/
theorem basisRows_no (A : Finset I) (b : Basis (Fin d) (ZMod 2) V) (hc : A.card < d) :
    ¬ reach (basisRows A (switches b)) univ (∑ v ∈ switches b, v) := by
  rintro ⟨f,hf,ht⟩
  obtain ⟨u,hu,hmiss⟩ := exists_mem_notMem_of_card_lt_card
    (show (A.image f).card < (switches b).card by
      rw [switches_card]; exact lt_of_le_of_lt card_image_le hc)
  obtain ⟨k,_,rfl⟩ := mem_image.mp hu
  have H : ∀ i : I, b.coord k (f i) = 0 := by
    intro i
    have hi := hf i (mem_univ i)
    by_cases ha : i ∈ A
    · rw [basisRows, ite_eq_left ha, mem_insert] at hi
      rcases hi with z | hin
      · rw [z, map_zero]
      obtain ⟨j,_,e⟩ := mem_image.mp hin
      have jk : j ≠ k := fun z => hmiss (mem_image.mpr ⟨i,ha,by rw [← e,z]⟩)
      rw [← e, Basis.coord_apply, b.repr_self_apply, ite_eq_right jk]
    · have z : f i = 0 := by simpa [basisRows,ha] using hi
      rw [z,map_zero]
  have hx := total_coord b k
  rw [← ht, map_sum, sum_eq_zero (fun i _ => H i)] at hx
  exact zero_ne_one hx

/-- A missing offset is nonzero. On a special row it needs at least two
basis terms, leaving one fewer old row but saving two basis positions. -/
theorem basisRows_saturated (A : Finset I) (b : Basis (Fin d) (ZMod 2) V)
    (hd : 2 ≤ d) (hc : A.card = d - 1) :
    saturated (basisRows A (switches b)) univ (∑ v ∈ switches b, v) := by
  refine ⟨basisRows_no A b (by omega), ?_⟩
  intro i _ u hu
  have h0 : u ≠ 0 := fun e => hu (e.symm ▸ basisRows_zero A (switches b) i)
  obtain ⟨T, hT, ht⟩ := binary_subset_sum (S := switches b) (x := u)
    (by rw [switches_span]; trivial)
  have hp : 1 ≤ T.card := by
    by_contra hn
    have he : T.card = 0 := by omega
    rw [card_eq_zero.mp he, sum_empty] at ht
    exact h0 ht.symm
  have hsize : (switches b \ T).card ≤ (A.erase i).card := by
    rw [card_sdiff_of_subset hT, switches_card]
    by_cases ha : i ∈ A
    · have hn : T.card ≠ 1 := by
        intro he
        obtain ⟨v,hv⟩ := card_eq_one.mp he
        rw [hv, sum_singleton] at ht
        exact hu (ht ▸ from_basisRows ha (hT (by rw [hv]; exact mem_singleton_self v)))
      rw [card_erase_of_mem ha]
      omega
    · rw [erase_eq_of_notMem ha, hc]
      omega
  rw [← ht, ← sum_sdiff_eq_sub hT]
  apply reach_distinct (a := A.erase i) (erase_subset_erase i (subset_univ A)) hsize
  · exact fun j _ => basisRows_zero _ _ j
  · intro j hj v hv
    exact from_basisRows (mem_erase.mp hj).2 (mem_sdiff.mp hv).1

theorem basisRows_residual (A : Finset I) (b : Basis (Fin d) (ZMod 2) V)
    (hc : A.card = d - 1) (T : Finset I) (ht : T.card ≤ d - 2) (hd : 2 ≤ d) :
    space (basisRows A (switches b)) (univ \ T) = ⊤ := by
  obtain ⟨i,hi,ht'⟩ := exists_mem_notMem_of_card_lt_card (show T.card < A.card by omega)
  have he : i ∈ univ \ T := mem_sdiff.mpr ⟨mem_univ i, ht'⟩
  apply top_unique
  rw [← switches_span b]
  apply Submodule.span_mono
  intro u hu
  exact ⟨i, he, from_basisRows hi hu⟩

end Ten

/-- The unit-switch family attains the algebraic upper bound for all d ≥ 2. -/
theorem allHistory_attainment [Fintype I] [Fintype V] [Module (ZMod 2) V]
    (hcard : Fintype.card I = Fintype.card V)
    (hge : 2 ≤ Module.finrank (ZMod 2) V) :
    ∃ (S : I → Finset V) (L : V), L ≠ 0 ∧ (∀ i, 0 ∈ S i) ∧ saturated S univ L ∧
      (∑ i, (S i).card) = Fintype.card I + (Module.finrank (ZMod 2) V - 1) *
        Module.finrank (ZMod 2) V ∧
      (∃ i, ∃ u ∈ S i, u ≠ (0 : V) ∧ u ≠ L) ∧
      (∀ T : Finset I, T.card ≤ Module.finrank (ZMod 2) V - 2 → space S (univ \ T) = ⊤) := by
  classical
  let d := Module.finrank (ZMod 2) V
  let b := Module.finBasis (ZMod 2) V
  have bound : d < Fintype.card I := by
    rw [hcard, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    exact Nat.lt_two_pow_self
  obtain ⟨A,_,hA⟩ := exists_subset_card_eq (s := (univ : Finset I))
    (show d - 1 ≤ (univ : Finset I).card by rw [card_univ]; omega)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by change 2 ≤ d at hge; omega)
  obtain ⟨u,hu,hu0,huL⟩ := Ten.single_ne_total b hge
  refine ⟨Ten.basisRows A (Ten.switches b), ∑ v ∈ Ten.switches b, v,
    Ten.total_ne b hge, Ten.basisRows_zero _ _, Ten.basisRows_saturated A b hge hA, ?_,
    ⟨i, u, Ten.from_basisRows hi hu, hu0, huL⟩,
    fun T ht => Ten.basisRows_residual A b hA T ht hge⟩
  rw [Ten.basisRows_sum, hA]

end Primrose
