module

public import Pivot

@[expose] public section

/-!
# Strategic extremizer for Theorem 2

Take a basis a, g₁,...,g_t with t=d−1, and write b for the sum of the g's.
Row i on the distinguished support offers 0, a, gᵢ and gᵢ+b.
These are exactly the manuscript's lists, with one selector replaced
by its translate by b, which exchanges its two on choices.
The proofs are uniform over the named sets of rows and vectors.
-/

namespace Primrose
open Module Finset

namespace Strategic

variable {I V : Type} [DecidableEq I] [AddCommGroup V] [Module (ZMod 2) V]

/-- A labelled set of basis vectors and one extra basis vector a. -/
structure Frame (I V : Type) [AddCommGroup V] [Module (ZMod 2) V] where
  rows : Finset I
  a : V
  g : I → V
  count : rows.card + 1 = finrank (ZMod 2) V
  many : 1 < rows.card
  height : ∃ h : V →ₗ[ZMod 2] ZMod 2, h a = 1 ∧ ∀ i ∈ rows, h (g i) = 0
  test : ∀ i ∈ rows, ∃ h : V →ₗ[ZMod 2] ZMod 2,
    h a = 0 ∧ h (g i) = 1 ∧ ∀ j ∈ rows, j ≠ i → h (g j) = 0
  decompose : ∀ x : V, ∃ T ⊆ rows, ∃ y : V,
    (y = 0 ∨ y = a) ∧ x = (∑ i ∈ T, g i) + y

lemma bit (v : ZMod 2) : v = 0 ∨ v = 1 := by
  have h := v.val_lt
  rw [← ZMod.natCast_zmod_val v]
  rcases (show v.val = 0 ∨ v.val = 1 by omega) with e | e <;> simp [e]

/-- Choose distinct physical rows indexed by the d−1 basis vectors other than a. -/
noncomputable def frame [Fintype I] [Fintype V]
    (hcard : Fintype.card I = Fintype.card V) (hd : 3 ≤ finrank (ZMod 2) V) :
    Frame I V := by
  let d := finrank (ZMod 2) V
  let B := finBasis (ZMod 2) V
  let k : Fin d := ⟨0, by omega⟩
  let e : I ≃ V := Fintype.equivOfCardEq hcard
  let g : Fin d → I := fun j => e.symm (B j)
  let T : Finset (Fin d) := univ.erase k
  have inj : Function.Injective g := e.symm.injective.comp B.injective
  have hT : T.card + 1 = d := by
    simpa only [card_univ, Fintype.card_fin] using card_erase_add_one (mem_univ k)
  refine ⟨T.image g, B k, e, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ inj]
    exact hT
  · rw [card_image_of_injective _ inj]
    omega
  · refine ⟨B.coord k, ?_, ?_⟩
    · rw [Basis.coord_apply, B.repr_self_apply, ite_eq_left rfl]
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have h := (mem_erase.mp hj).1
    simp [g, Basis.coord_apply, h]
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have h := (mem_erase.mp hj).1
    refine ⟨B.coord j, ?_, ?_, ?_⟩
    · simp [Basis.coord_apply, h.symm]
    · simp [g, Basis.coord_apply]
    intro m hm hne
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hm
    have hlj : l ≠ j := fun w => hne (congrArg g w)
    simp [g, Basis.coord_apply, hlj]
  · intro x
    let W := T.filter (fun j => B.repr x j = 1)
    refine ⟨W.image g, image_mono g (show W ⊆ T from filter_subset _ _), (B.repr x k) • B k, ?_, ?_⟩
    · rcases bit (B.repr x k) with h|h <;> simp [h]
    have hs : (∑ i ∈ W.image g, e i) = ∑ j ∈ T, B.repr x j • B j := by
      rw [sum_image inj.injOn]
      simp only [g, Equiv.apply_symm_apply]
      unfold W
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      rcases bit (B.repr x j) with h|h <;> simp [h]
    rw [hs]
    exact ((sum_erase_add univ (fun j => B.repr x j • B j) (mem_univ k)).trans
      (B.sum_repr x)).symm

namespace Frame

variable (F : Frame I V)

def b : V := ∑ i ∈ F.rows, F.g i

def goal : V := F.b + F.a

variable [DecidableEq V]

def allow (i : I) : Finset V :=
  if i ∈ F.rows then {0, F.a, F.g i, F.g i + F.b} else {0}

lemma zero_allow (i : I) : 0 ∈ F.allow i := by
  by_cases h : i ∈ F.rows <;> simp [allow,h]

lemma cases_allow {i : I} {v : V} (h : v ∈ F.allow i) :
    v = 0 ∨ i ∈ F.rows ∧ (v = F.a ∨ v = F.g i ∨ v = F.g i + F.b) := by
  by_cases hi : i ∈ F.rows <;> simpa [allow, hi] using h

omit [DecidableEq I] [DecidableEq V] in
lemma test_b {i : I} (hi : i ∈ F.rows) :
    ∃ h : V →ₗ[ZMod 2] ZMod 2,
    h F.a = 0 ∧ h (F.g i) = 1 ∧ h F.b = 1 ∧
      ∀ j ∈ F.rows, j ≠ i → h (F.g j) = 0 := by
  obtain ⟨h,ha,hg,hs⟩ := F.test i hi
  refine ⟨h,ha,hg,?_,hs⟩
  rw [b, map_sum, sum_eq_single_of_mem i hi (fun j hj hne => hs j hj hne), hg]

omit [DecidableEq I] [DecidableEq V] in
lemma height_b :
    ∃ h : V →ₗ[ZMod 2] ZMod 2, h F.a = 1 ∧ h F.b = 0 ∧
    ∀ i ∈ F.rows, h (F.g i) = 0 := by
  obtain ⟨h,ha,hs⟩ := F.height
  exact ⟨h,ha, by rw [b, map_sum, sum_eq_zero hs],hs⟩

omit [DecidableEq I] [DecidableEq V] in
lemma a_ne_zero : F.a ≠ 0 := by
  obtain ⟨h,ha,-⟩ := F.height
  intro he
  simp [he] at ha

omit [DecidableEq I] [DecidableEq V] in
lemma goal_ne_zero : F.goal ≠ 0 := by
  obtain ⟨h,ha,hb,-⟩ := F.height_b
  intro he
  have e := congrArg h he
  simp [goal,ha,hb] at e

omit [DecidableEq I] [DecidableEq V] in
lemma a_ne_goal : F.a ≠ F.goal := by
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.lt_trans Nat.zero_lt_one F.many)
  obtain ⟨c,ha,-,hb,-⟩ := F.test_b hi
  intro he
  have e := congrArg c he
  simp [goal,ha,hb] at e

lemma options {i : I} (hi : i ∈ F.rows) : F.a ∈ F.allow i ∧
    F.g i ∈ F.allow i ∧ F.g i + F.b ∈ F.allow i := by simp [allow, hi]

lemma size {i : I} (hi : i ∈ F.rows) : (F.allow i).card = 4 := by
  obtain ⟨f,fa,fb,fg⟩ := F.height_b
  obtain ⟨c,ca,ci,cb,-⟩ := F.test_b hi
  obtain ⟨j,hj,hn⟩ := exists_mem_ne F.many i
  obtain ⟨d,-,-,db,di⟩ := F.test_b hj
  have hn₁ : F.g i ≠ 0 := by
    intro h
    simp [h] at ci
  have hn₂ : F.g i + F.b ≠ 0 := by
    intro h
    have he := congrArg d h
    simp [di i hi hn.symm,db] at he
  have hn₃ : F.g i ≠ F.g i + F.b := by
    intro h
    have he := congrArg c h
    simp [ci,cb] at he
  have hn₄ : F.a ≠ F.g i := by
    intro h
    have he := congrArg f h
    simp [fa,fg i hi] at he
  have hn₅ : F.a ≠ F.g i + F.b := by
    intro h
    have he := congrArg f h
    simp [fa, fb,fg i hi] at he
  simp [allow,hi,card_insert_of_notMem,hn₁.symm,hn₂.symm,hn₃,hn₄,hn₅,F.a_ne_zero.symm]

lemma total [Fintype I] : (∑ i, (F.allow i).card) =
    Fintype.card I + (finrank (ZMod 2) V - 1) * 3 := by
  have he : ∀ i, (F.allow i).card = 1 + (if i ∈ F.rows then 3 else 0) := by
    intro i
    by_cases h : i ∈ F.rows
    · rw [F.size h, ite_eq_left h]
    · simp [allow,h]
  simp_rw [he]
  rw [sum_add_distrib, sum_ite_mem]
  simp [← F.count]

lemma strategic [Fintype I] (T : Finset I) (ht : T.card ≤ finrank (ZMod 2) V - 2) :
    F.goal ∈ space F.allow (univ \ T) := by
  have h := F.count
  obtain ⟨i,hi,hnot⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < F.rows.card by have := F.many; omega)
  have hm := mem_sdiff.mpr ⟨mem_univ i,hnot⟩
  obtain ⟨ha,hg,hb⟩ := F.options hi
  have m₁ := Pivot.enter (S := F.allow) hm hg
  have m₂ := Pivot.enter (S := F.allow) hm hb
  have m₃ := (space F.allow (univ \ T)).add_mem m₁ m₂
  rw [← add_assoc, ZModModule.add_self, zero_add] at m₃
  exact (space F.allow (univ \ T)).add_mem m₃ (Pivot.enter hm ha)

lemma no_reach [Fintype I] : ¬ reach F.allow univ F.goal := by
  rintro ⟨f,hf,sum⟩
  obtain ⟨h,ha,hb,hg⟩ := F.height_b
  -- Some row uses a, since it is the only source of its coordinate.
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ F.rows, f i = F.a := by
    by_contra hg'
    have hz : ∀ i ∈ (univ : Finset I), h (f i) = 0 := by
      intro i hu
      rcases F.cases_allow (hf i hu) with h₀ | ⟨hl,he | he | he⟩
      · simp [h₀]
      · exact (hg' ⟨i,hl,he⟩).elim
      · rw [he,hg i hl]
      · rw [he,map_add,hg i hl,hb,zero_add]
    have he := congrArg h sum
    rw [map_sum,sum_eq_zero hz,goal,map_add,hb,ha,zero_add] at he
    exact zero_ne_one he
  -- The i-coordinate of the target still needs a contributor.
  obtain ⟨c,ca,ci,cb,cz⟩ := F.test_b hi
  obtain ⟨j,hj,hjne,hcj⟩ : ∃ j ∈ F.rows, j ≠ i ∧ c (f j) ≠ 0 := by
    by_contra hbad
    have hz : ∀ j ∈ (univ : Finset I), c (f j) = 0 := by
      intro j hj
      by_cases hji : j = i
      · rw [hji,hi',ca]
      by_cases h0 : f j = 0
      · rw [h0,map_zero]
      have hmem := (F.cases_allow (hf j hj)).resolve_left h0
      by_contra h'
      exact hbad ⟨j,hmem.1,hji,h'⟩
    have he := congrArg c sum
    rw [map_sum,sum_eq_zero hz,goal,map_add,cb,ca,add_zero] at he
    exact zero_ne_one he
  obtain ⟨d,da,dj,db,dz⟩ := F.test_b hj
  -- Only row j can now contribute to the difference of these coordinates.
  have he : d (f j) = 0 := by
    rcases F.cases_allow (hf j (mem_univ j)) with h₀ | ⟨_,h₁ | h₂ | h₃⟩
    · rw [h₀,map_zero]
    · rw [h₁,da]
    · exact (hcj (h₂.symm ▸ cz _ hj hjne)).elim
    · rw [h₃,map_add,dj,db,ZModModule.add_self]
  have hz : ∀ l ∈ (univ : Finset I), l ≠ j → (c+d) (f l) = 0 := by
    intro l hl hlj
    by_cases hli : l = i
    · simp [hli,hi',ca,da]
    rcases F.cases_allow (hf l hl) with h₀ | ⟨hu,h₁ | h₂ | h₃⟩
    · rw [h₀,map_zero]
    · simp [h₁,ca,da]
    · simp [h₂,cz l hu hli,dz l hu hlj]
    · simp [h₃,cz l hu hli,dz l hu hlj,cb,db,ZModModule.add_self]
  have e := congrArg (c+d) sum
  rw [map_sum,sum_eq_single_of_mem j (mem_univ j) hz] at e
  apply hcj
  simpa [goal,he,ca,da,cb,db,ZModModule.add_self] using e

/-- Any smaller selection extends by zeros. -/
lemma pad {s t : Finset I} {x : V} (h : s ⊆ t) (hx : reach F.allow s x) :
    reach F.allow t x := by
  have hzero : reach F.allow (t \ s) 0 := Pivot.zero_choice (fun i _ => F.zero_allow i)
  have h' := Pivot.combine disjoint_sdiff hx hzero
  rwa [union_sdiff_of_subset h, add_zero] at h'

/-- A spare distinguished row realizes the only possible height change. -/
lemma add_height [Fintype I] {i : I} {T : Finset I} {x y : V}
    (hn : i ∉ T) (hx : reach F.allow T x)
    (hy : y = 0 ∨ y = F.a)
    (spare : y ≠ 0 → ∃ j ∈ F.rows, j ≠ i ∧ j ∉ T) :
    reach F.allow (univ.erase i) (x + y) := by
  have hT : T ⊆ (univ : Finset I).erase i := subset_erase.mpr ⟨subset_univ _, hn⟩
  rcases hy with rfl|rfl
  · rw [add_zero]
    exact F.pad hT hx
  obtain ⟨j,hj,hji,hjt⟩ := spare F.a_ne_zero
  have hin : j ∈ (univ : Finset I).erase i := mem_erase.mpr ⟨hji,mem_univ _⟩
  exact Pivot.restore hin (F.pad (subset_erase.mpr ⟨hT,hjt⟩) hx) (F.options hj).1

lemma choose {T : Finset I} (hT : T ⊆ F.rows) :
    reach F.allow T (∑ j ∈ T, F.g j) :=
  ⟨F.g, fun _ hj => (F.options (hT hj)).2.1, rfl⟩

lemma choose_flip {T : Finset I} (hT : T ⊆ F.rows) (hn : T.Nonempty) :
    reach F.allow T ((∑ j ∈ T, F.g j) + F.b) := by
  obtain ⟨j,hj⟩ := hn
  have h := Pivot.restore hj (F.choose ((erase_subset j T).trans hT))
    (F.options (hT hj)).2.2
  rwa [← add_assoc, sum_erase_add _ F.g hj] at h

/-- A missing option can be added on its prescribed row.  Use the chosen
support itself when the missing row has not been used, and the complement
when that row was already used or is an ordinary zero row. -/
lemma repair [Fintype I] {i : I} {u : V} (hu : u ∉ F.allow i) :
    reach F.allow (univ.erase i) (F.goal - u) := by
  obtain ⟨T,hT,y,hy,rfl⟩ := F.decompose u
  have hh : F.a + y = 0 ∨ F.a + y = F.a := by
    rcases hy with h|h
    · right; rw [h,add_zero]
    · left; rw [h,ZModModule.add_self]
  have hz : F.a + y ≠ 0 → y = 0 := by
    intro hn
    rcases hy with h|h
    · exact h
    · exact (hn (by rw [h,ZModModule.add_self])).elim
  by_cases hi : i ∈ F.rows \ T
  · obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    obtain ⟨ha,_,hb⟩ := F.options hi
    have ht : T.Nonempty := by
      by_contra hn
      have he : T = ∅ := not_nonempty_iff_eq_empty.mp hn
      apply hu
      rw [he,sum_empty,zero_add]
      rcases hy with h|h
      · rw [h]; exact F.zero_allow i
      · rw [h]; exact ha
    rw [goal,ZModModule.sub_eq_add,
      show F.b + F.a + ((∑ i ∈ T, F.g i) + y) =
        ((∑ i ∈ T, F.g i) + F.b) + (F.a + y) by ac_rfl]
    apply F.add_height hni (F.choose_flip hT ht) hh
    intro hn
    by_contra h
    have he : T = F.rows.erase i := by
      refine Subset.antisymm (subset_erase.mpr ⟨hT,hni⟩) ?_
      intro j hj
      obtain ⟨hji,hj⟩ := mem_erase.mp hj
      by_contra h'
      exact h ⟨j,hj,hji,h'⟩
    have heq : (∑ j ∈ T, F.g j) = F.g i + F.b := by
      rw [he,b,← add_sum_erase F.rows F.g hi,← add_assoc,ZModModule.add_self,zero_add]
    exact hu (by rw [hz hn,add_zero,heq]; exact hb)
  · have heq : F.goal - ((∑ j ∈ T, F.g j) + y) =
          (∑ j ∈ F.rows \ T, F.g j) + (F.a + y) := by
      rw [goal,b,sum_sdiff_eq_sub hT,ZModModule.sub_eq_add,ZModModule.sub_eq_add]
      ac_rfl
    rw [heq]
    apply F.add_height hi (F.choose sdiff_subset) hh
    intro hn
    by_contra h
    have sub : T ⊆ {i} := by
      intro j hj
      apply mem_singleton.mpr
      by_contra hji
      exact h ⟨j,hT hj,hji,fun w => (mem_sdiff.mp w).2 hj⟩
    apply hu
    rw [hz hn,add_zero]
    by_cases hit : i ∈ T
    · have hsing : T = {i} := Subset.antisymm sub (singleton_subset_iff.mpr hit)
      rw [hsing,sum_singleton]
      exact (F.options (hT hit)).2.1
    · have hempty : T = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        exact hit ((mem_singleton.mp (sub hj)) ▸ hj)
      rw [hempty,sum_empty]
      exact F.zero_allow i

theorem saturation [Fintype I] : saturated F.allow univ F.goal :=
  ⟨F.no_reach, fun _ _ _ hu => F.repair hu⟩

end Frame

end Strategic

variable {I V : Type} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- The allowance construction attaining the strategic edge count of Theorem 2.
The last clause supplies the neutral-response strategy's charge at every stage. -/
theorem strategic_attainment (hcard : Fintype.card I = Fintype.card V)
    (hd : 3 ≤ finrank (ZMod 2) V) :
    ∃ (S : I → Finset V) (L : V), L ≠ 0 ∧ (∀ i, 0 ∈ S i) ∧ saturated S univ L ∧
      (∑ i, (S i).card) = Fintype.card I + (finrank (ZMod 2) V - 1) * 3 ∧
      (∃ i, ∃ u ∈ S i, u ≠ (0 : V) ∧ u ≠ L) ∧
      (∀ T : Finset I, T.card ≤ finrank (ZMod 2) V - 2 → L ∈ space S (univ \ T)) := by
  classical
  let F := Strategic.frame hcard hd
  refine ⟨F.allow, F.goal, F.goal_ne_zero, F.zero_allow, F.saturation, F.total,
    ?_, F.strategic⟩
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.lt_trans Nat.zero_lt_one F.many)
  exact ⟨i,F.a,(F.options hi).1,F.a_ne_zero,F.a_ne_goal⟩

end Primrose
