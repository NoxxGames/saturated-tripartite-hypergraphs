module

public import EightTests
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! # Strategic proof, lines 123 to 132. The other side-eight minimizer

The row names are the integers 0 through 7. Columns and symbols live in
Binary 3. The map label lists their bits with the low bit first, so group
addition is XOR on these names. Only the baseline at row zero changes.
-/
namespace Primrose.Bounds.EightFixture
open Finset Ten

abbrev R := Rows 3
abbrev V := Binary 3

def label : R → V :=
  ![![0,0,0], ![1,0,0], ![0,1,0], ![1,1,0],
    ![0,0,1], ![1,0,1], ![0,1,1], ![1,1,1]]

theorem cardV : Fintype.card V = 8 := by simp [V, Binary, ZMod.card]
theorem side : Fintype.card R = Fintype.card V := by rw [cardV]; simp [R, Rows]

theorem label_inj : Function.Injective label := by
  unfold Function.Injective
  decide

noncomputable def names : R ≃ V :=
  Equiv.ofBijective label ((Fintype.bijective_iff_injective_and_card _).mpr ⟨label_inj, side⟩)

def base : R → V := Function.update label 0 (label 3)

def A : Finset V := {0, label 1, label 2}
def B : Finset V := {0, label 4, label 5, label 6, label 7}
def S (i : R) : Finset V := if i = 1 then A else if i = 2 then B else {0}

theorem label_zero : label 0 = 0 := by decide

theorem unchanged (i : R) (hi : i ≠ 0) : base i = names i :=
  Function.update_of_ne hi _ _

theorem placement :
    base 0 = label 3 ∧ base 1 = label 1 ∧ base 2 = label 2 ∧
    S 1 = A ∧ S 2 = B ∧ A.card = 3 ∧ B.card = 5 ∧
    ∀ i, i ≠ 1 → i ≠ 2 → S i = {0} := by
  decide

theorem anchor (i : R) : 0 ∈ S i := by
  by_cases hi : i = 1
  · simp [S, hi, A]
  by_cases hj : i = 2
  · simp [S, hj, B]
  simp [S, hi, hj]

theorem target_three : target base = label 3 := by
  have ht : (∑ i, label i) = 0 := by
    have hd : 2 ≤ Module.finrank (ZMod 2) V := by simp [V, Binary]
    exact (names.sum_comp (fun x => x)).trans (Placement.sum_vectors hd)
  have he := sum_erase_add univ label (mem_univ 0)
  rw [label_zero, add_zero, ht] at he
  rw [target, base, sum_update_of_mem (mem_univ _), sdiff_singleton_eq_erase, he, add_zero]
  exact neg_eq_of_add_eq_zero_left (ZModModule.add_self _)

theorem mate_eq : B = Eight.mate (label 3) A := by
  ext x
  rw [Eight.mem_mate]
  obtain ⟨i, rfl⟩ := names.surjective x
  change label i ∈ B ↔ label 3 + label i ∉ A
  revert i
  decide

/-- The sole missing sum, both complement identities and both span tests
are applied to these concrete sets. -/
theorem pair_tests : Eight.Tests A B (label 3) := by
  have ha : A ∈ Eight.rows V 3 := Eight.mem_rows.mpr (by decide)
  have hm := Eight.tests_of_row cardV ha (show label 3 ∉ A by decide)
  rwa [← mate_eq] at hm

theorem spanA : label 3 ∈ lin A := by
  rw [show label 3 = label 1 + label 2 by decide]
  exact (lin A).add_mem (Submodule.subset_span (show label 1 ∈ A by decide))
    (Submodule.subset_span (show label 2 ∈ A by decide))

theorem spanB : label 3 ∈ lin B := by
  rw [show label 3 = label 4 + label 7 by decide]
  exact (lin B).add_mem (Submodule.subset_span (show label 4 ∈ B by decide))
    (Submodule.subset_span (show label 7 ∈ B by decide))

theorem seven_out : label 7 ∉ lin A := by
  obtain ⟨g, _, _, gap⟩ := plane_gap pair_tests.zeroA (show A.card = 3 by decide)
  have he := (gap _ spanA).resolve_left (by decide)
  intro h
  have hx := (gap _ h).resolve_left (by decide)
  exact (by decide : label 7 ≠ label 3) (hx.trans he.symm)

/-- A pair of offsets extends by zero on all other rows, provided an
omitted special row contributes zero. -/
private theorem realize_pair (T : Finset R) {u v : V} (hu : u ∈ A) (hv : v ∈ B)
    (h₁ : 1 ∉ T → u = 0) (h₂ : 2 ∉ T → v = 0) : reach S T (u + v) := by
  refine ⟨fun i => (if i = 1 then u else 0) + (if i = 2 then v else 0), ?_, ?_⟩
  · intro i _
    by_cases hi : i = 1
    · subst i
      simpa [S] using hu
    by_cases hj : i = 2
    · subst i
      simpa [S] using hv
    simp [S, hi, hj]
  · rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
    have h₁' : (if 1 ∈ T then u else 0) = u := by split <;> simp_all
    have h₂' : (if 2 ∈ T then v else 0) = v := by split <;> simp_all
    rw [h₁', h₂']

theorem full_sumset (x : V) : reach S univ x ↔ x ≠ label 3 := by
  constructor
  · rintro ⟨f, hf, rfl⟩ h
    have he : (∑ i, f i) = f 1 + f 2 := by
      rw [← sum_subset (s₁ := ({1, 2} : Finset R)) (subset_univ _) (f := f) ?_,
        sum_pair (by decide : (1 : R) ≠ 2)]
      intro i hi hn
      simp only [mem_insert, mem_singleton, not_or] at hn
      simpa [S, hn.1, hn.2] using hf i hi
    exact (pair_tests.missing _).mpr h
      ⟨f 1, by simpa [S] using hf 1 (mem_univ _), f 2,
        by simpa [S] using hf 2 (mem_univ _), he.symm⟩
  · intro hx
    have nh : ¬ Eight.hole A B x := fun h => hx ((pair_tests.missing _).mp h)
    obtain ⟨u, hu, v, hv, rfl⟩ := not_not.mp nh
    exact realize_pair univ hu hv (by simp) (by simp)

/-- In the removed row, any missing offset restores the target. -/
theorem offset_saturation : saturated S univ (target base) := by
  rw [target_three]
  refine ⟨fun h => (full_sumset _).mp h rfl, ?_⟩
  intro i _ d hd
  rw [ZModModule.sub_eq_add]
  by_cases hi : i = 1
  · subst i
    have hA : d ∉ A := by simpa [S] using hd
    have hb : label 3 + d ∈ B := by rw [mate_eq, Eight.mem_mate, xcancel]; exact hA
    have h := realize_pair (univ.erase 1) pair_tests.zeroA hb (fun _ => rfl) (by simp)
    rwa [zero_add] at h
  by_cases hj : i = 2
  · subst i
    have hB : d ∉ B := by simpa [S] using hd
    have ha : label 3 + d ∈ A := by
      rw [mate_eq, Eight.mem_mate, not_not] at hB
      exact hB
    have h := realize_pair (univ.erase 2) ha pair_tests.zeroB (by simp) (fun _ => rfl)
    rwa [add_zero] at h
  have h0 : d ≠ 0 := by simpa [S, hi, hj] using hd
  have hn : label 3 + d ≠ label 3 := fun h => h0 (add_left_cancel
    (h.trans (add_zero _).symm))
  have nh : ¬ Eight.hole A B (label 3 + d) := fun h => hn ((pair_tests.missing _).mp h)
  obtain ⟨u, hu, v, hv, he⟩ := not_not.mp nh
  rw [← he]
  exact realize_pair _ hu hv (by simp [Ne.symm hi]) (by simp [Ne.symm hj])

theorem physical : physicalSaturated base S :=
  (Displacement.actual_saturation side).mpr offset_saturation

/-- Repair uses the very column and symbol of the inserted physical triple. -/
theorem insertion (i : R) (b c : V) (h : ¬ member base S i b c) :
    ∃ y z : R ≃ V, y i = b ∧ z i = c ∧
      ∀ j, j ≠ i → member base S j (y j) (z j) :=
  repair_uses_insertion physical h

theorem zero_insertion : ¬ member base S 0 0 0 ∧
    ∃ y z : R ≃ V, y 0 = 0 ∧ z 0 = 0 ∧
      ∀ j, j ≠ 0 → member base S j (y j) (z j) := by
  have h : ¬ member base S 0 0 0 := by unfold member; decide
  exact ⟨h, insertion _ _ _ h⟩

/-- Row 1 supplies displacement zero at every physical column. -/
theorem zero_displacement (b : V) : member base S 1 b b := by
  rw [member, offset, sub_self]
  decide

theorem shadows : completePairs base S := by
  refine ⟨?_, ?_, ?_⟩
  · intro i b
    exact ⟨base i + b, by simpa [member, offset] using anchor i⟩
  · intro i c
    exact ⟨c - base i, by simpa [member, offset] using anchor i⟩
  · intro b c
    by_cases h : c - b = 0
    · rw [sub_eq_zero.mp h]
      exact ⟨1, zero_displacement b⟩
    obtain ⟨i, hi⟩ := names.surjective (c - b)
    have hn : i ≠ 0 := by
      intro e
      subst i
      exact h (hi.symm.trans label_zero)
    refine ⟨i, ?_⟩
    rw [member, offset, unchanged i hn, hi, sub_self]
    exact anchor i

theorem edge_count : (edges base S).card = 112 := by
  rw [Ten.edges_card, cardV]
  decide

theorem includeA {T : Finset R} (h : 1 ∈ T) : lin A ≤ space S T := by
  apply Submodule.span_le.mpr
  intro x hx
  exact Pivot.enter h (by simpa [S] using (show x ∈ A from hx))

theorem includeB {T : Finset R} (h : 2 ∈ T) : lin B ≤ space S T := by
  apply Submodule.span_le.mpr
  intro x hx
  exact Pivot.enter h (by simpa [S] using (show x ∈ B from hx))

/-- At most one pin cannot delete both rows spanning the target. -/
theorem stable (T : Finset R) (ht : T.card ≤ 1) :
    target base ∈ space S (univ \ T) := by
  rw [target_three]
  by_cases h : 1 ∈ T
  · have h₂ : 2 ∉ T := fun h' => (by decide : (1 : R) ≠ 2) (card_le_one.mp ht _ h _ h')
    exact includeB (mem_sdiff.mpr ⟨mem_univ _, h₂⟩) spanB
  · exact includeA (mem_sdiff.mpr ⟨mem_univ _, h⟩) spanA

/-- A single strict fractional solution exists on all surviving edges after
any legal pin, and at the empty history. -/
theorem positive : positiveThrough base S 1 :=
  positive_through_replacement names 0 unchanged anchor 1 (by rw [cardV])

theorem accept_through (k : ℕ) (hk : k ≤ 1) : accepts base S k := by
  apply accepts_of_neutral names 0 unchanged anchor k (by rw [cardV]; omega)
  · exact fun T ht => stable T (ht.trans hk)
  · exact fun T ht => positive T (ht.trans hk)

theorem accept_one : accepts base S 1 := accept_through 1 le_rfl

theorem first_two : firstRejects base S 2 :=
  ⟨fun k hk => accept_through k (by omega), (theorem2 3 (by decide)).rejectionBound base S physical.1⟩

theorem extremal : extremizer base S 3 112 :=
  ⟨physical, edge_count, shadows, first_two, positive⟩

/-- This very chart attains the strategic minimum, over the full spectrum. -/
theorem strategic_minimum : IsLeast (strategicSpectrum R V 3) (edges base S).card := by
  refine ⟨⟨base, S, physical, accept_one, rfl⟩, ?_⟩
  rw [edge_count]
  exact (theorem2 3 (by decide)).strategicMin.2

/-- One concrete repair of (0,0,0), in integer names. The coordinate lists
are permutations. Rows 1 through 7 all use neutral displacements. -/
def repairY : R → R := ![0,2,4,6,3,1,7,5]
def repairZ : R → R := ![0,3,6,5,7,4,1,2]

theorem repair_tables :
    Function.Bijective (fun i => label (repairY i)) ∧
    Function.Bijective (fun i => label (repairZ i)) ∧
    label (repairY 0) = 0 ∧ label (repairZ 0) = 0 ∧
    (∀ i, i ≠ 0 → offset base i (label (repairY i)) (label (repairZ i)) = 0 ∧
      member base S i (label (repairY i)) (label (repairZ i))) := by
  refine ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, side⟩,
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, side⟩, label_zero, label_zero, ?_⟩
  · exact label_inj.comp (show Function.Injective repairY by unfold Function.Injective; decide)
  · exact label_inj.comp (show Function.Injective repairZ by unfold Function.Injective; decide)
  · intro i hi
    have h : ∀ j, j ≠ 0 → offset base j (label (repairY j)) (label (repairZ j)) = 0 := by
      decide
    exact ⟨h i hi, by rw [member, h i hi]; exact anchor i⟩

/-- The selected physical triple is (row 2, column 0, symbol 6). -/
def pinY (_ : R) : V := 0
def pinZ (_ : R) : V := label 6

theorem pin_offset : offset base 2 0 (label 6) = label 4 := by decide

theorem pin_present : member base S 2 0 (label 6) := by
  rw [member, pin_offset]
  decide

theorem pin_legal : legal base S {2} pinY pinZ := by
  refine ⟨by simp, by simp, ?_⟩
  intro i hi
  rw [mem_singleton.mp hi]
  exact pin_present

theorem pin_charge : charge base {2} pinY pinZ = label 7 := by
  rw [charge, target_three, sum_singleton]
  change label 3 - offset base 2 0 (label 6) = label 7
  rw [pin_offset]
  decide

/-- The residual span has exactly the generators in A. -/
theorem surviving_space : space S (univ \ {2}) = lin A := by
  refine le_antisymm ?_ (includeA (by simp))
  apply Submodule.span_le.mpr
  rintro x ⟨i, hi, hx⟩
  have h₂ : i ≠ 2 := fun h => (mem_sdiff.mp hi).2 (mem_singleton.mpr h)
  by_cases h₁ : i = 1
  · subst i
    exact Submodule.subset_span (show x ∈ A by simpa [S] using hx)
  · have h : x = 0 := by simpa [S, h₁, h₂] using hx
    rw [h]
    exact (lin A).zero_mem

theorem pin_not_signed : ¬ signed base S {2} pinY pinZ := by
  intro hw
  have h : charge base {2} pinY pinZ ∈ space S (univ \ {2}) :=
    generated_le_space _ _ (signed_charge pin_legal hw)
  rw [pin_charge, surviving_space] at h
  exact seven_out h

theorem pin_positive :
    fractional true base S (univ.erase 2) (univ.erase 0) (univ.erase (label 6)) := by
  have h := positive {2} (by simp) pinY pinZ pin_legal
  simpa only [image_singleton, pinY, pinZ, sdiff_singleton_eq_erase] using h

theorem not_all_signed : ¬ allSigned base S 1 :=
  fun h => pin_not_signed (h {2} (card_singleton _) pinY pinZ pin_legal)

theorem not_every_signed : ¬ everySigned base S 1 := fun h => not_all_signed (h 1 le_rfl)

/-- The physical edge, offset, charge and both outcomes refer to one pin. -/
theorem named_pin :
    ((2 : R), (0 : V), label 6) ∈ edges base S ∧
    offset base 2 0 (label 6) = label 4 ∧ legal base S {2} pinY pinZ ∧
    charge base {2} pinY pinZ = label 7 ∧ label 7 ∉ lin A ∧
    ¬ signed base S {2} pinY pinZ ∧
    fractional true base S (univ.erase 2) (univ.erase 0) (univ.erase (label 6)) :=
  ⟨mem_filter.mpr ⟨mem_univ _, pin_present⟩, pin_offset, pin_legal, pin_charge, seven_out,
    pin_not_signed, pin_positive⟩

/-- Both minimum counts are 112. This named chart attains the strategic
minimum while failing the all-history condition already at one pin. -/
theorem fixture :
    target base = label 3 ∧ extremizer base S 3 112 ∧ accepts base S 1 ∧
    IsLeast (strategicSpectrum R V 3) (edges base S).card ∧
    IsLeast (universalSpectrum R V 3) 112 ∧ ¬ everySigned base S 1 :=
  ⟨target_three, extremal, accept_one, strategic_minimum,
    (theorem2 3 (by decide)).universalMin, not_every_signed⟩

end Primrose.Bounds.EightFixture
