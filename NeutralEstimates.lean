module

public import Estimates

@[expose] public section

/-!
# Surviving neutral incidence, with one possible baseline replacement

Abstract the three incidences by a map f from one axis to another. Off
a set of at most one exceptional input this map is injective. First remove
every matched input. On the output side remove only matched images of
unexceptional inputs and account for the exceptional image separately.
-/

namespace Primrose

open Finset

namespace Margin

variable {α β : Type} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
lemma interval_sum (s : Finset α) (v : α → ℚ) (c : ℚ)
    (h : ∀ i, -c ≤ v i ∧ v i ≤ 1 + c) :
    -(s.card : ℚ) * c ≤ ∑ i ∈ s, v i ∧ (∑ i ∈ s, v i) ≤ (s.card : ℚ) * (1 + c) := by
  constructor
  · have he : (∑ _i ∈ s, -c) ≤ ∑ i ∈ s, v i := sum_le_sum (fun i _ => (h i).1)
    simpa only [sum_const, nsmul_eq_mul, mul_neg, neg_mul] using he
  · have he : (∑ i ∈ s, v i) ≤ ∑ _i ∈ s, (1 + c) := sum_le_sum (fun i _ => (h i).2)
    simpa only [sum_const, nsmul_eq_mul] using he

lemma missed_output_bound [Fintype β] {A B : Finset α} {Z : Finset β}
    {n r : ℕ} {f : α → β} (hA : A.card = n)
    (hm : Fintype.card β = n+r) (hB : B.card ≤ 1)
    (hf : ∀ i ∉ B, ∀ j ∉ B, f i = f j → i = j) :
    (Z \ ((A.filter fun i => f i ∈ Z) \ B).image f).card ≤ r + 1 := by
  have hinj : Set.InjOn f ↑(A \ B) := by
    intro i hi j hj
    exact hf i (mem_sdiff.mp hi).2 j (mem_sdiff.mp hj).2
  have hd : Disjoint ((A \ B).image f) (Z \ ((A.filter fun i => f i ∈ Z) \ B).image f) := by
    apply disjoint_left.mpr
    intro y hy hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    obtain ⟨h₃,h₄⟩ := mem_sdiff.mp hn
    exact h₄ (mem_image.mpr ⟨i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨h₁,h₃⟩,h₂⟩, rfl⟩)
  have hu := card_le_univ ((A \ B).image f ∪ (Z \ ((A.filter fun i => f i ∈ Z) \ B).image f))
  rw [card_union_of_disjoint hd,card_image_of_injOn hinj,hm] at hu
  have h₁ : (A \ B).card + (A ∩ B).card = A.card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr (by
      intro i hi hj
      exact (mem_sdiff.mp hi).2 (mem_inter.mp hj).2) :
      Disjoint (A \ B) (A ∩ B)), sdiff_union_inter]
  have h₂ : (A ∩ B).card ≤ B.card := card_le_card inter_subset_right
  omega

/-- Scalar interval arithmetic after the sets have been counted. M inputs are
unmatched. C is the complement of the good image, and D the exceptional part. -/
lemma arithmetic {M C D E r : ℕ} {u p v w c : ℚ}
    (hmc : M + D = C) (hDE : D ≤ E) (hC : C ≤ r + 1) (hc : 0 ≤ c)
    (h₁ : -(M:ℚ) * c ≤ u ∧ u ≤ (M:ℚ) * (1+c))
    (h₂ : -(M:ℚ) * c ≤ p ∧ p ≤ (M:ℚ) * (1+c))
    (h₃ : -(C:ℚ) * c ≤ v ∧ v ≤ (C:ℚ) * (1+c))
    (h₄ : -(D:ℚ) * c ≤ w ∧ w ≤ (D:ℚ) * (1+c)) :
    -(E:ℚ) - 3*((r:ℚ)+1)*c ≤ u + p + v - w ∧
    u + p + v - w ≤ 3*((r:ℚ)+1)*(1+c) := by
  have htot : 2*(M:ℚ) + C + D ≤ 3*((r:ℚ)+1) := by
    exact_mod_cast (show 2*M + C + D ≤ 3*(r+1) by omega)
  have hed : (D:ℚ) ≤ E := by exact_mod_cast hDE
  have hdd : 0 ≤ (D:ℚ) := by exact_mod_cast Nat.zero_le D
  constructor
  · have hb := mul_le_mul_of_nonneg_right htot hc
    linarith only [h₁.1, h₂.1, h₃.1, h₄.2, hb, hed]
  · have hb := mul_le_mul_of_nonneg_right htot (show 0 ≤ 1+c by linarith)
    linarith only [h₁.2, h₂.2, h₃.2, h₄.1, hb, hdd]

/-- One estimate covers a row, a column, or a symbol, by choosing f. -/
theorem axis [Fintype β] (A B : Finset α) (Z : Finset β) (f : α → β)
    {n r : ℕ} (hA : A.card = n) (hZ : Z.card = n)
    (hm : Fintype.card β = n+r) (hB : B.card ≤ 1)
    (hf : ∀ i ∉ B, ∀ j ∉ B, f i = f j → i = j)
    (q : ℚ) (p : α → ℚ) (w : β → ℚ) {c : ℚ} (hc : 0 ≤ c)
    (hq : -c ≤ q ∧ q ≤ 1+c)
    (hp : ∀ i, -c ≤ p i ∧ p i ≤ 1+c)
    (hw : ∀ j, -c ≤ w j ∧ w j ≤ 1+c) :
    let t := (n:ℚ)*q + (∑ i ∈ A, p i) + (∑ j ∈ Z, w j) -
        ∑ i ∈ A, ∑ j ∈ Z, if j = f i then q + p i + w j else 0;
    -(B.card:ℚ) - 3*((r:ℚ)+1)*c ≤ t ∧ t ≤ 3*((r:ℚ)+1)*(1+c) := by
  let S := A.filter fun i => f i ∈ Z
  let G := S \ B
  let M := A \ S
  let C := Z \ G.image f
  let D := S \ G
  have hSA : S ⊆ A := filter_subset _ _
  have hGS : G ⊆ S := sdiff_subset
  have hGZ : G.image f ⊆ Z := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (hGS hi)).2
  have hInj : Set.InjOn f ↑G := by
    intro i hi j hj
    exact hf _ (mem_sdiff.mp hi).2 _ (mem_sdiff.mp hj).2
  have hD : D ⊆ B := by
    intro i hi
    obtain ⟨hs,hg⟩ := mem_sdiff.mp hi
    by_contra hn
    exact hg (mem_sdiff.mpr ⟨hs,hn⟩)
  have hC : C.card ≤ r+1 := missed_output_bound (Z := Z) hA hm hB hf
  have hmc : M.card + D.card = C.card := by
    have e1 : M.card + S.card = n := (card_sdiff_add_card_eq_card hSA).trans hA
    have e2 : D.card + G.card = S.card := card_sdiff_add_card_eq_card hGS
    have e3 : C.card + (G.image f).card = n := (card_sdiff_add_card_eq_card hGZ).trans hZ
    rw [card_image_of_injOn hInj] at e3
    omega
  have he :
      (∑ i ∈ A, ∑ j ∈ Z, if j = f i then q + p i + w j else 0) =
      (∑ _ ∈ S, q) + (∑ i ∈ S, p i) + (∑ i ∈ S, w (f i)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    exact sum_ite_eq' Z (f i) (fun j => q + p i + w j)
  have heq : (n:ℚ)*q = (∑ _ ∈ M, q) + (∑ _ ∈ S, q) := by
    rw [sum_sdiff hSA, sum_const,hA,nsmul_eq_mul]
  have hep : (∑ i ∈ A, p i) = (∑ i ∈ M, p i) + (∑ i ∈ S, p i) := (sum_sdiff hSA).symm
  have hew : (∑ j ∈ Z, w j) = (∑ j ∈ C, w j) + (∑ i ∈ G, w (f i)) := by
    rw [← sum_image hInj, sum_sdiff hGZ]
  have heg : (∑ i ∈ S, w (f i)) = (∑ i ∈ D, w (f i)) + (∑ i ∈ G, w (f i)) :=
    (sum_sdiff hGS).symm
  have ident : (n:ℚ)*q + (∑ i ∈ A, p i) + (∑ j ∈ Z, w j) -
        (∑ i ∈ A, ∑ j ∈ Z, if j = f i then q + p i + w j else 0) =
      (∑ _ ∈ M, q) + (∑ i ∈ M, p i) + (∑ j ∈ C, w j) - (∑ i ∈ D, w (f i)) := by
    rw [he,heq,hep,hew,heg]
    abel
  dsimp only
  rw [ident]
  exact arithmetic hmc (card_le_card hD) hC hc
    (interval_sum M (fun _ => q) c (fun _ => hq)) (interval_sum M p c hp)
    (interval_sum C w c hw) (interval_sum D (fun i => w (f i)) c (fun _ => hw _))

end Margin

/-- The three requested bounds. Only the cardinality assumptions and the
single possible replacement are needed here. The strict margin hypothesis
is used after these estimates by the positive-solution argument. -/
theorem neutral_estimates {I V : Type} [Fintype I] [Fintype V] [DecidableEq I]
    [AddCommGroup V] [DecidableEq V] {a : I → V} {X : Finset I} {Y Z : Finset V}
    {n r : ℕ} (e : I ≃ V) (b : I) (ha : ∀ i, i ≠ b → a i = e i)
    (hx : X.card = n) (hy : Y.card = n) (hz : Z.card = n)
    (hm : Fintype.card V = n+r) (_hn : 3*(r+1) < n) :
    Estimates a X Y Z n r := by
  intro p q w c hc hp hq hw
  refine ⟨?_,?_,?_⟩
  · intro i _
    have h := Margin.axis Y ∅ Z (fun j => a i + j) hy hz hm (by simp)
      (fun _ _ _ _ e => add_left_cancel e) (p i) q w hc (hp i) hq hw
    simpa only [card_empty, Nat.cast_zero, neg_zero, zero_sub, neg_mul] using h
  · intro j _
    have h := Margin.axis X {b} Z (fun i => a i + j) hx hz hm (by simp) (by
      intro i hi k hk he
      have hf : a i = a k := add_right_cancel he
      rw [ha i (by simpa using hi), ha k (by simpa using hk)] at hf
      exact e.injective hf) (q j) p w hc (hq j) hp hw
    dsimp only
    have eq :
        (∑ i ∈ X, ∑ k ∈ Z, if k = a i+j then p i+q j+w k else 0) =
        (∑ i ∈ X, ∑ k ∈ Z, if k = a i+j then q j+p i+w k else 0) := by
      apply sum_congr rfl
      intro i _
      rw [add_comm (p i) (q j)]
    rw [eq]
    simpa only [card_singleton,Nat.cast_one] using h
  · intro k _
    have h := Margin.axis X {b} Y (fun i => k - a i) hx hy hm (by simp) (by
      intro i hi j hj he
      have hf : a i = a j := sub_right_inj.mp he
      rw [ha i (by simpa using hi),ha j (by simpa using hj)] at hf
      exact e.injective hf) (w k) p q hc (hw k) hp hq
    dsimp only
    have eq :
        (∑ i ∈ X, ∑ j ∈ Y, if k = a i+j then p i+q j+w k else 0) =
        (∑ i ∈ X, ∑ j ∈ Y, if j = k - a i then w k+p i+q j else 0) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      have hab : (j = k - a i) ↔ k = a i + j := by
        rw [eq_sub_iff_add_eq', eq_comm]
      rw [if_congr hab.symm (by ac_rfl : p i + q j + w k = w k + p i + q j) rfl]
    rw [eq]
    simpa only [card_singleton,Nat.cast_one] using h

end Primrose
