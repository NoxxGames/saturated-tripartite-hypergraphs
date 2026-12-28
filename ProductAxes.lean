module

public import CyclicRows

@[expose] public section

/-!
# Product displacements, heterogeneous coordinate sizes

One group consists of d−1 free axis rows. In coordinate j an arbitrary
positive number of intervals forms the residual list [0, q(j)−2].
-/

namespace Primrose.ProductRows
open Finset Ten

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

abbrev Grid (q : J → ℕ) := (j : J) → ZMod (q j)

variable {q : J → ℕ} [∀ j, NeZero (q j)]

def axis (q : J → ℕ) (j : J) : ZMod (q j) →+ Grid q :=
  AddMonoidHom.single (fun i => ZMod (q i)) j

omit [Fintype J] [∀ j, NeZero (q j)] in
lemma own (j : J) (x : ZMod (q j)) : axis q j x j = x := Pi.single_eq_same (M:=fun k => ZMod (q k)) j x

omit [Fintype J] [∀ j, NeZero (q j)] in
lemma other {j i : J} (ne : i ≠ j) (x : ZMod (q j)) : axis q j x i = 0 :=
  Pi.single_eq_of_ne (M:=fun k => ZMod (q k)) ne x

omit [Fintype J] [∀ j, NeZero (q j)] in
lemma inj (j : J) : Function.Injective (axis q j) :=
  Pi.single_injective (M:=fun k => ZMod (q k)) j

omit [∀ j, NeZero (q j)] in
lemma expand (x : Grid q) : (∑ j : J, axis q j (x j)) = x := by
  funext i
  rw [Finset.sum_apply (M:=fun k => ZMod (q k)) i univ (fun j => axis q j (x j)),sum_eq_single_of_mem i (mem_univ i) (fun j _ ne => other (Ne.symm ne) _),own]

def rays (q : J → ℕ) [∀ j, NeZero (q j)] (j : J) : Finset (Grid q) :=
  ((univ : Finset (ZMod (q j))).erase 0).image (axis q j)

def axes (q : J → ℕ) [∀ j, NeZero (q j)] : Finset (Grid q) :=
  insert 0 (univ.biUnion (rays q))

def segment (q : J → ℕ) [∀ j, NeZero (q j)] (j : J) (w : ℕ) : Finset (Grid q) :=
  (Cyclic.low (q j) w).image (axis q j)

def missing (q : J → ℕ) : Grid q := fun _ => -1

lemma axis_mem (j : J) (x : ZMod (q j)) : axis q j x ∈ axes q := by
  have h : 0 ∈ axes q := mem_insert_self _ _
  by_cases hn : x=0
  · rwa [hn,map_zero]
  · exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_univ _,
      mem_image.mpr ⟨x,mem_erase.mpr ⟨hn,mem_univ _⟩,rfl⟩⟩)

lemma seg_zero (j : J) (u : ℕ) : (0 : Grid q) ∈ segment q j u :=
  mem_image.mpr ⟨0,Cyclic.low_zero _ _,map_zero _⟩

lemma seg_size (j : J) (u : ℕ) (hu : u < q j) : (segment q j u).card = u+1 := by
  rw [segment,card_image_of_injective _ (inj _),Cyclic.low_size hu]

lemma axes_size (q : J → ℕ) [∀ j, NeZero (q j)] :
    (axes q).card = 1 + ∑ j, (q j-1) := by
  have hv : ∀ i : J, (0 : Grid q) ∉ rays q i := by
    intro i h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    exact (mem_erase.mp hx).1 (inj i (he.trans (map_zero _).symm))
  have hz : (0 : Grid q) ∉ (univ.biUnion (rays q)) := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact hv i hi
  have hd : (↑(univ : Finset J) : Set J).PairwiseDisjoint (rays q) := by
    intro i _ j _ ne
    refine disjoint_left.mpr ?_
    intro v h₁ h₂
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
    obtain ⟨y,_,he⟩ := mem_image.mp h₂
    have h := congrFun he i
    rw [own,other ne] at h
    exact (mem_erase.mp hx).1 h.symm
  rw [axes,card_insert_of_notMem hz,card_biUnion hd,Nat.add_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [rays,card_image_of_injective _ (inj _),card_erase_of_mem (mem_univ _),card_univ,ZMod.card]

omit [Fintype J] [∀ j, NeZero (q j)] in
lemma axis_of_single (x : Grid q) (j : J) (h : ∀ i, i ≠ j → x i = 0) :
    x = axis q j (x j) := by
  funext i
  by_cases hi : i=j
  · subst i; rw [own]
  · rw [other hi,h _ hi]

lemma miss_axes {u : Grid q} (hu : u ∉ axes q) :
    ∃ j l, j ≠ l ∧ u j ≠ 0 ∧ u l ≠ 0 := by
  obtain ⟨j,hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! h
    exact hu (by rw [show u=0 by funext i;exact h i];exact mem_insert_self _ _)
  by_contra! h
  have hk : ∀ i, i ≠ j → u i=0 := fun i hi => h j i (Ne.symm hi) hj
  exact hu ((axis_of_single u j hk).symm ▸ axis_mem j _)

/- Given fewer free axes than coordinates, at least one coordinate
does not receive a contribution from any of these rows. -/
omit [Fintype I] [DecidableEq I] in
lemma untouched {R : Finset I} (hR : R.card < Fintype.card J) (f : I → Grid q)
    (h : ∀ i ∈ R, f i ∈ axes q) :
    ∃ j, (∑ i ∈ R, f i) j = 0 := by
  let L := fun i : I => univ.filter fun j => f i j ≠ 0
  have size : ∀ i ∈ R, (L i).card ≤ 1 := by
    intro i hi
    rcases mem_insert.mp (h i hi) with hz | hh
    · simp [L,hz]
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hh
    obtain ⟨x,_,he⟩ := mem_image.mp hj
    have sub : L i ⊆ {j} := by
      intro k hk
      apply mem_singleton.mpr
      by_contra hn
      exact (mem_filter.mp hk).2 (by rw [← he,other hn])
    exact (card_le_card sub).trans (card_singleton _).le
  have small : (R.biUnion L).card < (univ : Finset J).card := by
    rw [card_univ]
    exact lt_of_le_of_lt (card_biUnion_le.trans
      ((sum_le_sum size).trans (by simp : (∑ _i ∈ R, (1:ℕ)) ≤ R.card))) hR
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨j,?_⟩
  rw [Finset.sum_apply (M:=fun k => ZMod (q k)) j R f]
  exact sum_eq_zero fun i hi => by
    by_contra hn
    exact hj (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)

variable {S : I → Finset (Grid q)}

omit [Fintype I] in
lemma cover_on_axes {R : Finset I} (hr : ∀ i ∈ R, S i = axes q)
    (P : Finset J) (x : Grid q) (hc : P.card ≤ R.card) :
    reach S R (∑ j ∈ P, axis q j (x j)) := by
  let f := fun j => axis q j (x j)
  have hf : (↑P : Set J).Pairwise fun i j => f i = f j → f i = 0 := by
    intro i _ j _ h e
    have h0 := congrFun e i
    unfold f at h0 ⊢
    rw [own,other h] at h0
    rw [h0,map_zero]
  have eq : (∑ v ∈ P.image f, v) = ∑ j ∈ P, axis q j (x j) :=
    sum_image_of_pairwise_eq_zero (g:=id) hf
  rw [← eq]
  apply Ten.reach_distinct (a:=R) (Subset.refl _) (card_image_le.trans hc)
  · intro i hi
    rw [hr _ hi]
    exact mem_insert_self _ _
  · intro i hi
    rw [hr _ hi]
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact axis_mem _ _

omit [Fintype I] in
lemma cover_segment {A : Finset I} (j : J) (w : I → ℕ)
    (hS : ∀ i ∈ A, S i = segment q j (w i))
    (hw : (∑ i ∈ A,w i) < q j) {x : ZMod (q j)}
    (hx : x ∈ Cyclic.low (q j) (∑ i ∈ A,w i)) :
    reach S A (axis q j x) := by
  obtain ⟨f,hf,hs⟩ := (Cyclic.low_reach (R:=fun i => Cyclic.low (q j) (w i))
    (W:=w) (fun i _ => rfl) hw x).mpr hx
  refine ⟨fun i => axis q j (f i),?_,?_⟩
  · intro i hi
    rw [hS i hi]
    exact mem_image.mpr ⟨_,hf i hi,rfl⟩
  · rw [← map_sum,hs]

end Primrose.ProductRows
