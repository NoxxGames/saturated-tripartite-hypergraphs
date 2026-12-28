module

public import CloneProof

@[expose] public section

/-!
# Lifting the subgroup condition and blocking every padded response strategy

Project a surviving row set back only to its original rows. The added rows
offer no nonzero offset and so do not alter the generated subgroup.
-/

namespace Primrose.Clones
open Finset Ten

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {p : ℕ}
variable {S : G → Finset G} {x : Fin p ↪ G}

def original (T : Finset (Side G p)) : Finset G := univ.filter fun v => up p v ∈ T

omit [AddCommGroup G] in
lemma original_mem (T : Finset (Side G p)) (v : G) :
    v ∈ original T ↔ up p v ∈ T := by simp [original]

omit [AddCommGroup G] in
lemma original_size (T : Finset (Side G p)) : (original T).card ≤ T.card := by
  have h : (original T).image (up p) ⊆ T := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact (original_mem _ _).mp hv
  have hinj : Function.Injective (up (G:=G) p) := fun _ _ he => Sum.inl.inj he
  rw [← card_image_of_injective _ hinj]
  exact card_le_card h

omit [AddCommGroup G] in
lemma original_erase (T : Finset (Side G p)) (u : G) :
    original (T.erase (up p u)) = (original T).erase u := by
  ext i
  simp [original_mem,up]

omit [AddCommGroup G] in
lemma original_univ (p : ℕ) :
    original (univ : Finset (Side G p)) = univ := by ext; simp [original_mem]

lemma gen_original (zeroOnly : ∀ j, S (x j) = {0}) (T : Finset (Side G p)) :
    generated (lists S x) T = generated S (original T) := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro v ⟨i,hi,hm⟩
    cases i with
    | inl i =>
      exact AddSubgroup.subset_closure (k:={w | ∃ j ∈ original T, w ∈ S j})
        ⟨i,(original_mem T i).mpr hi,hm⟩
    | inr j =>
      change v ∈ S (x j) at hm
      rw [zeroOnly,mem_singleton] at hm
      rw [hm]
      exact (generated S _).zero_mem
  · apply (AddSubgroup.closure_le _).mpr
    rintro v ⟨i,hi,hm⟩
    exact AddSubgroup.subset_closure (k:={w | ∃ j ∈ T, w ∈ lists S x j})
      ⟨up p i,(original_mem T i).mp hi,hm⟩

theorem generation (zeroOnly : ∀ j, S (x j) = {0}) {k : ℕ}
    (hg : ∀ T : Finset G, T.card ≤ k → generated S (univ \ T) = ⊤)
    (T : Finset (Side G p)) (hT : T.card ≤ k) :
    generated (lists S x) (univ \ T) = ⊤ := by
  have he : original (univ \ T) = univ \ original T := by ext; simp [original_mem]
  rw [gen_original zeroOnly,he]
  exact hg _ ((original_size T).trans hT)

theorem strategy_projection (zeroOnly : ∀ j, S (x j) = {0})
    {k : ℕ} {T : Finset (Side G p)} {v : G}
    (hc : canA (lists S x) k T v) : canA S k (original T) v := by
  induction k generalizing T v with
  | zero =>
    rwa [canA,gen_original zeroOnly] at hc
  | succ n ih =>
    rw [canA,gen_original zeroOnly] at hc
    rw [canA]
    refine ⟨hc.1,?_⟩
    intro i hi
    obtain ⟨u,hu,h⟩ := hc.2 (up p i) ((original_mem _ i).mp hi)
    exact ⟨u,hu,by simpa only [original_erase] using ih h⟩

theorem reject {a : G → G} {y z : Fin p ↪ G} {k : ℕ}
    (neutral : ∀ j, z j = a (x j)+y j) (zeroOnly : ∀ j, S (x j) = {0})
    (h : ¬canA S k univ (target a)) :
    ¬ canA (lists S x) k univ (Host.charge (row a x) (down y) (down z)) := by
  rw [keep_charge neutral]
  intro hr
  apply h
  simpa only [original_univ] using strategy_projection zeroOnly hr

section Bounds

omit [AddCommGroup G] in
lemma small_fibre {f : Side G p → G} {v i j}
    (hs : ∀ t, f t = v → t = i ∨ t = j) :
    (univ.filter fun t => f t = v).card ≤ 2 := by
  apply le_trans _ (card_le_two (a:=i) (b:=j))
  apply card_le_card
  intro t ht
  simpa only [mem_insert,mem_singleton] using hs t (mem_filter.mp ht).2

omit [AddCommGroup G] in
lemma copy_rows {a : G → G} {b : G} (ha : ∀ i, i ≠ b → a i=i)
    (huniq : ∀ j i, a i = a (x j) → i = x j) :
    Host.copies (row a x) (p+1) := by
  constructor
  · intro v
    by_cases h : ∃ j, a (x j) = v
    · obtain ⟨j,rfl⟩ := h
      refine small_fibre (i:=up p (x j)) (j:=Sum.inr j) ?_
      intro t ht
      cases t with
      | inl u => exact Or.inl (congrArg (up p) (huniq j u ht))
      | inr l => exact Or.inr (congrArg Sum.inr (x.injective (huniq j (x l) ht)))
    · refine small_fibre (i:=up p b) (j:=up p v) ?_
      intro t ht
      cases t with
      | inl u =>
        by_cases hu : u=b
        · exact Or.inl (congrArg (up p) hu)
        · have he : u=v := (ha _ hu).symm.trans ht
          exact Or.inr (congrArg (up p) he)
      | inr l => exact (h ⟨l,ht⟩).elim
  · let extras := (univ : Finset (Fin p)).image (Sum.inr : Fin p → Side G p)
    refine ⟨insert (up p b) extras, ?_, ?_⟩
    · apply le_trans (card_insert_le ..)
      exact Nat.add_le_add_right (by simpa using (card_image_le (s:=univ)
        (f:=(Sum.inr : Fin p → Side G p)))) _
    · have old (i : Side G p) (hi : i ∈ univ \ insert (up p b) extras) :
          up p (row a x i) = i := by
        cases i with
        | inr u =>
          exact ((mem_sdiff.mp hi).2 (mem_insert_of_mem
            (mem_image.mpr ⟨u,mem_univ _,rfl⟩))).elim
        | inl u =>
          have hn : u ≠ b := fun e => (mem_sdiff.mp hi).2
            (mem_insert.mpr (Or.inl (congrArg (up p) e)))
          exact congrArg (up p) (ha u hn)
      intro i hi j hj he
      exact (old _ hi).symm.trans ((congrArg (up p) he).trans (old _ hj))

omit [AddCommGroup G] in
lemma copy_side (x : Fin p ↪ G) : Host.copies (down x) p := by
  constructor
  · intro v
    by_cases h : ∃ j, x j = v
    · obtain ⟨j,rfl⟩ := h
      refine small_fibre (i:=up p (x j)) (j:=Sum.inr j) ?_
      intro t ht
      cases t with
      | inl u => exact Or.inl (congrArg (up p) ht)
      | inr l => exact Or.inr (congrArg Sum.inr (x.injective ht))
    · refine small_fibre (i:=up p v) (j:=up p v) ?_
      intro t ht
      cases t with
      | inl u => exact Or.inl (congrArg (up p) ht)
      | inr l => exact (h ⟨l,ht⟩).elim
  · let extras := (univ : Finset (Fin p)).image (Sum.inr : Fin p → Side G p)
    refine ⟨extras,by simpa [extras] using (card_image_le (s:=univ)
      (f:=(Sum.inr : Fin p → Side G p))),?_⟩
    have old (i : Side G p) (hi : i ∈ univ \ extras) : up p (down x i) = i := by
      cases i with
      | inl u => rfl
      | inr u => exact ((mem_sdiff.mp hi).2 (mem_image.mpr ⟨u,mem_univ _,rfl⟩)).elim
    intro i hi j hj he
    exact (old _ hi).symm.trans ((congrArg (up p) he).trans (old _ hj))

end Bounds
end Primrose.Clones
