module

public import Model

@[expose] public section

/-!
# Lemma 10 of the signed-history theorem

Here a formal partial selection consists only of offsets. The proof needs charge
necessity just for the restriction of a repair to the other nonsingleton rows.
PhysicalTen proves the physical formulation separately, without assuming that
an arbitrary partial selection can always be pinned.
-/
namespace Primrose
open Finset

variable {I V : Type} [DecidableEq I] [AddCommGroup V]
variable {S : I → Finset V} {s : Finset I} {L : V} {i : I}

namespace Ten

/-- The subgroup of offsets on the rows that remain. -/
def generated (S : I → Finset V) (s : Finset I) : AddSubgroup V :=
  AddSubgroup.closure {x | ∃ j ∈ s, x ∈ S j}

/-- The number d(G) in the paper, as a genuine minimum on a finite group. -/
noncomputable def generators (G : Type) [AddCommGroup G] [Finite G] : ℕ :=
  sInf {n : ℕ | ∃ D : Finset G, D.card = n ∧ AddSubgroup.closure (D : Set G) = ⊤}

theorem generators_spec (G : Type) [AddCommGroup G] [Finite G] :
    ∃ D : Finset G, D.card = generators G ∧ AddSubgroup.closure (D : Set G) = ⊤ := by
  let := Fintype.ofFinite G
  apply Nat.sInf_mem (s := {n : ℕ | ∃ D : Finset G, D.card = n ∧
    AddSubgroup.closure (D : Set G) = ⊤})
  refine ⟨_, univ, rfl, top_unique ?_⟩
  intro x _
  exact AddSubgroup.subset_closure (mem_univ x)

omit [DecidableEq I] in
theorem nonspecial_zero (hz : ∀ j ∈ s, 0 ∈ S j) (hi : i ∈ s) (he : i ∉ special S s)
    {x : V} (hx : x ∈ S i) : x = 0 := by
  have hb : (S i).card ≤ 1 := le_of_not_gt fun h => he (mem_filter.mpr ⟨hi, h⟩)
  exact card_le_one.mp hb x hx 0 (hz i hi)

omit [AddCommGroup V] in
theorem pins_subset (S : I → Finset V) (s : Finset I) (i : I) :
    (special S s).erase i ⊆ s.erase i := by
  intro j hj
  obtain ⟨hne, hs⟩ := mem_erase.mp hj
  exact mem_erase.mpr ⟨hne, (mem_filter.mp hs).1⟩

/-- The singleton rows outside the pins and row i can only contribute zero. -/
theorem pins_sum (hz : ∀ j ∈ s, 0 ∈ S j)
    {f : I → V} (hf : ∀ j ∈ s.erase i, f j ∈ S j) :
    ∑ j ∈ (special S s).erase i, f j = ∑ j ∈ s.erase i, f j := by
  apply sum_subset (pins_subset S s i)
  intro j hj hn
  obtain ⟨hne, hjs⟩ := mem_erase.mp hj
  exact nonspecial_zero hz hjs (fun h => hn (mem_erase.mpr ⟨hne, h⟩)) (hf j hj)

/-- All generators left after this pin set belong to the one unpinned special row. -/
theorem residual_le (hz : ∀ j ∈ s, 0 ∈ S j) (i : I) :
    generated S (s \ (special S s).erase i) ≤ AddSubgroup.closure (S i : Set V) := by
  apply (AddSubgroup.closure_le _).mpr
  rintro x ⟨j, hj, hx⟩
  obtain ⟨hjs, hn⟩ := mem_sdiff.mp hj
  by_cases he : j = i
  · subst j
    exact AddSubgroup.subset_closure hx
  · have hx0 := nonspecial_zero hz hjs (fun h => hn (mem_erase.mpr ⟨he, h⟩)) hx
    rw [hx0]
    exact (AddSubgroup.closure (S i : Set V)).zero_mem

/-- This removes the redundant generator 0 for the counting step. -/
theorem erase_zero_top [DecidableEq V] {A : Finset V}
    (hA : AddSubgroup.closure (A : Set V) = ⊤) :
    AddSubgroup.closure (A.erase 0 : Set V) = ⊤ := by
  apply top_unique
  rw [← hA]
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  by_cases h : x = 0
  · subst x
    exact (AddSubgroup.closure (A.erase 0 : Set V)).zero_mem
  · exact AddSubgroup.subset_closure (show x ∈ (A.erase 0 : Set V) from mem_erase.mpr ⟨h,hx⟩)

theorem row_count [Finite V] {A : Finset V} (h0 : (0 : V) ∈ A)
    (hA : AddSubgroup.closure (A : Set V) = ⊤) : generators V + 1 ≤ A.card := by
  classical
  have h : generators V ≤ (A.erase 0).card :=
    Nat.sInf_le (s := {n : ℕ | ∃ D : Finset V, D.card = n ∧
      AddSubgroup.closure (D : Set V) = ⊤}) ⟨A.erase 0, rfl, erase_zero_top hA⟩
  rw [card_erase_of_mem h0] at h
  have hp := card_pos.mpr (show A.Nonempty from ⟨0,h0⟩)
  omega

theorem sum_count (hz : ∀ j ∈ s, 0 ∈ S j) {d : ℕ}
    (hS : ∀ i ∈ special S s, d + 1 ≤ (S i).card) :
    s.card + (special S s).card * d ≤ ∑ i ∈ s, (S i).card := by
  classical
  calc
    _ = ∑ i ∈ s, (1 + if i ∈ special S s then d else 0) := by
      rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr (show special S s ⊆ s from filter_subset _ _)]
      simp
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      by_cases he : j ∈ special S s
      · rw [ite_eq_left he, add_comm]
        exact hS _ he
      · rw [ite_eq_right he, add_zero]
        exact card_pos.mpr ⟨0, hz _ hj⟩

omit [DecidableEq I] in
theorem binary_le [Module (ZMod 2) V] (S : I → Finset V) (s : Finset I) :
    space S s ≤ AddSubgroup.toZModSubmodule 2 (generated S s) := by
  apply Submodule.span_le.mpr
  intro x hx
  exact AddSubgroup.subset_closure (k := {x | ∃ j ∈ s, x ∈ S j}) hx

theorem span_top_of_closure [Module (ZMod 2) V] {A : Finset V}
    (h : AddSubgroup.closure (A : Set V) = ⊤) :
    Submodule.span (ZMod 2) (A : Set V) = ⊤ := by
  have hh : AddSubgroup.closure (A : Set V) ≤
      (Submodule.span (ZMod 2) (A : Set V)).toAddSubgroup :=
    (AddSubgroup.closure_le _).mpr (fun _ hx => Submodule.subset_span hx)
  rw [h] at hh
  apply top_unique
  intro x _
  exact hh (show x ∈ (⊤ : AddSubgroup V) from trivial)

theorem binary_row_count [Module (ZMod 2) V] {A : Finset V} (h0 : (0 : V) ∈ A)
    (h : AddSubgroup.closure (A : Set V) = ⊤) :
    Module.finrank (ZMod 2) V + 1 ≤ A.card := by
  classical
  have hdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (A.erase 0 : Set V))
      ≤ (A.erase 0).card := finrank_span_finset_le_card _
  rw [span_top_of_closure (erase_zero_top h), finrank_top, card_erase_of_mem h0] at hdim
  have hp := card_pos.mpr (show A.Nonempty from ⟨0,h0⟩)
  omega

end Ten

/-- Lemma 10 in the abelian allowance model. Only the exact length is used.
The case of one special row uses the empty history. -/
theorem lemma10_abelian (hz : ∀ j ∈ s, 0 ∈ S j) (hsat : saturated S s L)
    (hc : ∀ T ⊆ s, T.card = (special S s).card - 1 →
      ∀ f : I → V, (∀ j ∈ T, f j ∈ S j) →
        L - (∑ j ∈ T, f j) ∈ Ten.generated S (s \ T))
    (hi : i ∈ special S s) : AddSubgroup.closure (S i : Set V) = ⊤ := by
  apply top_unique
  intro u _
  by_cases hu : u ∈ S i
  · exact AddSubgroup.subset_closure hu
  obtain ⟨f,hf,hsum⟩ := hsat.2 i (mem_filter.mp hi).1 u hu
  have hsub := (Ten.pins_subset S s i).trans (erase_subset i s)
  have h := hc _ hsub (card_erase_of_mem hi) f (fun _ hj => hf _ (Ten.pins_subset S s i hj))
  rw [Ten.pins_sum hz hf, hsum, sub_sub_cancel] at h
  exact Ten.residual_le hz i h

theorem lemma10_abelian_sum [Finite V] (hz : ∀ j ∈ s, 0 ∈ S j) (hsat : saturated S s L)
    (hc : ∀ T ⊆ s, T.card = (special S s).card - 1 →
      ∀ f : I → V, (∀ j ∈ T, f j ∈ S j) →
        L - (∑ j ∈ T, f j) ∈ Ten.generated S (s \ T)) :
    s.card + (special S s).card * Ten.generators V ≤ ∑ j ∈ s, (S j).card :=
  Ten.sum_count hz fun _ hi =>
    Ten.row_count (hz _ (mem_filter.mp hi).1) (lemma10_abelian hz hsat hc hi)

/-- Binary row bound in the shared interface. -/
theorem lemma10_binary [Module (ZMod 2) V] {d : ℕ}
    (hz : ∀ j ∈ s, 0 ∈ S j) (hsat : saturated S s L)
    (hc : ∀ T ⊆ s, T.card ≤ (special S s).card - 1 →
      ∀ f : I → V, (∀ j ∈ T, f j ∈ S j) → L - (∑ j ∈ T, f j) ∈ space S (s \ T))
    (hd : Module.finrank (ZMod 2) V = d) (hi : i ∈ special S s) :
    d + 1 ≤ (S i).card := by
  rw [← hd]
  apply Ten.binary_row_count (hz i (mem_filter.mp hi).1)
  apply lemma10_abelian hz hsat _ hi
  intro T hT he f hf
  exact Ten.binary_le S (s \ T) (hc T hT he.le f hf)

theorem lemma10_binary_sum [Module (ZMod 2) V] {d : ℕ}
    (hz : ∀ j ∈ s, 0 ∈ S j) (hsat : saturated S s L)
    (hc : ∀ T ⊆ s, T.card ≤ (special S s).card - 1 →
      ∀ f : I → V, (∀ j ∈ T, f j ∈ S j) → L - (∑ j ∈ T, f j) ∈ space S (s \ T))
    (hd : Module.finrank (ZMod 2) V = d) :
    s.card + (special S s).card * d ≤ ∑ j ∈ s, (S j).card :=
  Ten.sum_count hz (fun _ hi => lemma10_binary hz hsat hc hd hi)

end Primrose
