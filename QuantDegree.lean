module

public import QuantNeutral

@[expose] public section

/-! Count nonneutral degrees on the surviving physical box. The maximum
includes all three parts, extending by zero on vertices outside the box. -/
namespace Primrose.Sharp.Quant
open Finset Balance

variable {I V : Type}
  {X : Finset I} {Y Z : Finset V} {K : I → V → V → Prop}

def onBox (X : Finset I) (Y Z : Finset V) (K : I → V → V → Prop) (i : I) (j k : V) : Prop :=
  i ∈ X ∧ j ∈ Y ∧ k ∈ Z ∧ K i j k

open Classical in
noncomputable def degree (X : Finset I) (Y Z : Finset V) (K : I → V → V → Prop) :
    Nodes I V → ℕ
  | .inl i => ((Y ×ˢ Z).filter fun p => onBox X Y Z K i p.1 p.2).card
  | .inr (.inl j) => ((X ×ˢ Z).filter fun p => onBox X Y Z K p.1 j p.2).card
  | .inr (.inr k) => ((X ×ˢ Y).filter fun p => onBox X Y Z K p.1 p.2 k).card

open Classical in
noncomputable def distribute (X : Finset I) (Y Z : Finset V) (K : I → V → V → Prop)
    (ε : ℚ) : Table I V := fun i j k => if onBox X Y Z K i j k then ε else 0

open Classical in
private theorem sum_slice {A B : Type} (s : Finset A) (t : Finset B) (P : A → B → Prop)
    (ε : ℚ) :
    (∑ i ∈ s, ∑ j ∈ t, if P i j then ε else 0) =
      (((s ×ˢ t).filter fun p => P p.1 p.2).card : ℚ) * ε := by
  rw [← sum_product' (f := fun i j => if P i j then ε else 0), ← sum_filter,
    sum_const, nsmul_eq_mul]

theorem demand (X : Finset I) (Y Z : Finset V) (K : I → V → V → Prop) (ε : ℚ)
    (x : Nodes I V) :
    margin X Y Z (distribute X Y Z K ε) x = (degree X Y Z K x : ℚ) * ε := by
  rcases x with i | j | k
  · exact sum_slice Y Z (fun j k => onBox X Y Z K i j k) ε
  · exact sum_slice X Z (fun i k => onBox X Y Z K i j k) ε
  · exact sum_slice X Y (fun i j => onBox X Y Z K i j k) ε

variable [Fintype I] [Fintype V]

noncomputable def maxDegree (X : Finset I) (Y Z : Finset V) (K : I → V → V → Prop) : ℕ :=
  univ.sup (degree X Y Z K)

theorem degree_le (X : Finset I) (Y Z : Finset V) (K : I → V → V → Prop)
    (x : Nodes I V) : degree X Y Z K x ≤ maxDegree X Y Z K :=
  le_sup (f := degree X Y Z K) (mem_univ x)

theorem attained [Nonempty V] (X : Finset I) (Y Z : Finset V) (K : I → V → V → Prop) :
    ∃ x, maxDegree X Y Z K = degree X Y Z K x := by
  have : Nonempty (Nodes I V) := ⟨col (Classical.arbitrary V)⟩
  obtain ⟨x, _, h⟩ := exists_mem_eq_sup univ univ_nonempty (degree X Y Z K)
  exact ⟨x, h⟩

theorem degree_pos {i : I} {j k : V} (hi : i ∈ X) (hj : j ∈ Y) (hk : k ∈ Z)
    (he : K i j k) : 0 < maxDegree X Y Z K := by
  classical
  apply lt_of_lt_of_le _ (degree_le X Y Z K (row i))
  rw [row, degree, card_pos]
  exact ⟨(j,k), mem_filter.mpr ⟨mem_product.mpr ⟨hj,hk⟩, hi,hj,hk,he⟩⟩

theorem degree_zero : maxDegree X Y Z K = 0 ↔
    ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, ¬K i j k := by
  classical
  constructor
  · intro h i hi j hj k hk he
    exact (degree_pos hi hj hk he).ne' h
  intro h
  have no (i j k) : ¬ onBox X Y Z K i j k := fun he =>
    h i he.1 j he.2.1 k he.2.2.1 he.2.2.2
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  rintro (i|j|k) _ <;> simp [degree, no]

theorem demand_range (X : Finset I) (Y Z : Finset V) (K : I → V → V → Prop)
    {ε : ℚ} (he : 0 ≤ ε) (x : Nodes I V) :
    0 ≤ margin X Y Z (distribute X Y Z K ε) x ∧
      margin X Y Z (distribute X Y Z K ε) x ≤ (maxDegree X Y Z K : ℚ)*ε := by
  rw [demand]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) he,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degree_le X Y Z K x)) he⟩

end Primrose.Sharp.Quant
