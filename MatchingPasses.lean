module

public import General

@[expose] public section

/-! # Section 7. A genuine matching supplies every level of the promise

For the OR restriction we need an implication for arbitrary supports, even
after inserting an arbitrary set of triples. The witnesses below follow a
fixed matching through the Host recursion.
-/
namespace Primrose.Bounds
open Finset
variable {I : Type} [DecidableEq I]

section Margins
variable {R : Type} [AddCommMonoid R]

/-- Put weight p i on each triple of the matching and zero elsewhere. -/
private def weight (y z : I ≃ I) (p : I → R) (i j k : I) : R :=
  if y i = j ∧ z i = k then p i else 0

/-- On any union of matching triples, the marginal weights are the specified
row weights transported by the two permutations. -/
private theorem margins (y z : I ≃ I) (p : I → R) (X Y Z : Finset I)
    (hy : ∀ i, y i ∈ Y ↔ i ∈ X) (hz : ∀ i, z i ∈ Z ↔ i ∈ X) :
    (∀ i ∈ X, (∑ j ∈ Y, ∑ k ∈ Z, weight y z p i j k) = p i) ∧
    (∀ j ∈ Y, (∑ i ∈ X, ∑ k ∈ Z, weight y z p i j k) = p (y.symm j)) ∧
    (∀ k ∈ Z, (∑ i ∈ X, ∑ j ∈ Y, weight y z p i j k) = p (z.symm k)) := by
  have sk (i : I) (hi : i ∈ X) (j : I) :
      ∑ k ∈ Z, weight y z p i j k = if y i = j then p i else 0 := by
    by_cases h : y i = j <;> simp [weight, h, (hz i).mpr hi]
  have sj (i : I) (hi : i ∈ X) (k : I) :
      ∑ j ∈ Y, weight y z p i j k = if z i = k then p i else 0 := by
    by_cases h : z i = k <;> simp [weight, h, (hy i).mpr hi]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [sum_congr rfl (fun j _ => sk i hi j)]
    simp [(hy i).mpr hi]
  · intro j hj
    have hx : y.symm j ∈ X := (hy _).mp (by simpa using hj)
    rw [sum_congr rfl (fun i hi => sk i hi j)]
    simp [← Equiv.eq_symm_apply, hx]
  · intro k hk
    have hx : z.symm k ∈ X := (hz _).mp (by simpa using hk)
    rw [sum_congr rfl (fun i hi => sj i hi k)]
    simp [← Equiv.eq_symm_apply, hx]

end Margins

variable [Fintype I] {H : I → I → I → Prop} {y z : I ≃ I}

private theorem survives (e : I ≃ I) (T : Finset I) (i : I) :
    e i ∈ univ \ T.image e ↔ i ∈ univ \ T := by
  simp only [mem_sdiff, mem_univ, e.injective.mem_finset_image]

private theorem signed_matching (h : ∀ i, H i (y i) (z i)) (T : Finset I) :
    Host.signed H T y z := by
  let p (i : I) : ℤ := if i ∈ T then 0 else 1
  obtain ⟨r, c, s⟩ := margins y z p univ univ univ (by simp) (by simp)
  refine ⟨weight y z p, ?_, fun i => r i (mem_univ _), ?_, ?_⟩
  · intro i j k hn
    have he : y i = j ∧ z i = k := by
      by_contra hne
      simp [weight, hne] at hn
    obtain ⟨rfl, rfl⟩ := he
    have hi : i ∉ T := by
      intro hi
      simp [weight, p, hi] at hn
    rw [y.injective.mem_finset_image, z.injective.mem_finset_image]
    exact ⟨hi, hi, hi, h i⟩
  · intro j
    obtain ⟨i, rfl⟩ := y.surjective j
    rw [c _ (mem_univ _), y.symm_apply_apply]
    simp only [p, y.injective.mem_finset_image]
  · intro k
    obtain ⟨i, rfl⟩ := z.surjective k
    rw [s _ (mem_univ _), z.symm_apply_apply]
    simp only [p, z.injective.mem_finset_image]

private theorem fractional_matching (h : ∀ i, H i (y i) (z i)) (T : Finset I) :
    Host.fractional false H (univ \ T) (univ \ T.image y) (univ \ T.image z) := by
  obtain ⟨r, c, s⟩ := margins y z (fun _ => (1 : ℚ)) _ _ _ (survives y T) (survives z T)
  refine ⟨weight y z (fun _ => 1), ?_, r, c, s⟩
  intro i _ j _ k _
  by_cases he : y i = j ∧ z i = k
  · obtain ⟨rfl, rfl⟩ := he
    simp [weight, h i]
  · simp [weight, he]

private theorem pairs_matching (h : ∀ i, H i (y i) (z i)) (T : Finset I) :
    Host.pairTests H (univ \ T) (univ \ T.image y) (univ \ T.image z) := by
  let Y : ↥(univ \ T) ≃ ↥(univ \ T.image y) :=
    y.subtypeEquiv (fun i => (survives y T i).symm)
  let Z : ↥(univ \ T) ≃ ↥(univ \ T.image z) :=
    z.subtypeEquiv (fun i => (survives z T i).symm)
  refine ⟨⟨Y, fun i => ⟨_, (Z i).property, h i⟩⟩,
    ⟨Z, fun i => ⟨_, (Y i).property, h i⟩⟩, ⟨Y.symm.trans Z, ?_⟩⟩
  intro j
  refine ⟨Y.symm j, (Y.symm j).property, ?_⟩
  have hh : H (Y.symm j) (Y (Y.symm j)) (Z (Y.symm j)) := h _
  rw [Y.apply_symm_apply] at hh
  exact hh

omit [Fintype I] in
private theorem extend_agreement {T : Finset I} {u v : I → I} (h : ∀ j ∈ T, u j = v j)
    (i : I) : ∀ j ∈ insert i T, Function.update u i (v i) j = v j := by
  intro j hj
  rcases mem_insert.mp hj with rfl | hj
  · exact Function.update_self _ _ _
  · by_cases he : j = i
    · simp [he]
    · rw [Function.update_of_ne he, h j hj]

/-- An arbitrary prefix of the same matching passes the entire remaining
test. Outside the pinned rows the two stored maps can take any values. -/
theorem matching_test (h : ∀ i, H i (y i) (z i)) (k : ℕ) (T : Finset I)
    (u v : I → I) (hu : ∀ i ∈ T, u i = y i) (hv : ∀ i ∈ T, v i = z i) :
    Host.test H k T u v := by
  induction k generalizing T u v with
  | zero =>
    rw [Host.test, Host.signed, image_congr hu, image_congr hv]
    exact ⟨signed_matching h T, fractional_matching h T, pairs_matching h T⟩
  | succ k ih =>
    have reply (i : I) (hi : i ∉ T) :
        i ∉ T ∧ y i ∉ T.image y ∧ z i ∉ T.image z ∧ H i (y i) (z i) ∧
        Host.test H k (insert i T) (Function.update u i (y i)) (Function.update v i (z i)) := by
      rw [y.injective.mem_finset_image, z.injective.mem_finset_image]
      exact ⟨hi, hi, hi, h i, ih _ _ _ (extend_agreement hu i) (extend_agreement hv i)⟩
    rw [Host.test, image_congr hu, image_congr hv]
    refine ⟨fun i hi => ⟨y i, z i, reply i hi⟩, ?_, ?_⟩
    · intro j hj
      obtain ⟨i, rfl⟩ := y.surjective j
      exact ⟨i, z i, reply i (fun hi => hj (mem_image_of_mem y hi))⟩
    · intro j hj
      obtain ⟨i, rfl⟩ := z.surjective j
      exact ⟨i, y i, reply i (fun hi => hj (mem_image_of_mem z hi))⟩

/-- A YES input belongs to the promise at every depth, even beyond the side. -/
theorem matching_passes (h : ∃ y z : I ≃ I, ∀ i, H i (y i) (z i)) (k : ℕ) :
    Host.passes H k := by
  obtain ⟨y, z, hm⟩ := h
  exact matching_test hm k ∅ id id (by simp) (by simp)

end Primrose.Bounds
