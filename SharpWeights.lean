module

public import GameA
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Two tools for the two sharpness examples. The margin identity works on
the surviving box only, so there are no hypotheses on weights outside it. -/
namespace Primrose.Sharp
open Finset

variable {V K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
  {X Y Z : Finset V} {E : V → V → V → Prop} {w : V → V → V → K}

/-- The non-strict version of the three margins, with arbitrary edge support. -/
structure UnitOn (X Y Z : Finset V) (E : V → V → V → Prop) (w : V → V → V → K) : Prop where
  support : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, 0 ≤ w i j k ∧ (w i j k ≠ 0 → E i j k)
  row : ∀ i ∈ X, (∑ j ∈ Y, ∑ k ∈ Z, w i j k) = 1
  col : ∀ j ∈ Y, (∑ i ∈ X, ∑ k ∈ Z, w i j k) = 1
  symb : ∀ k ∈ Z, (∑ i ∈ X, ∑ j ∈ Y, w i j k) = 1

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem row_sum (X Y Z : Finset V) (w : V → V → V → K) (f : V → K)
    (hr : ∀ i ∈ X, (∑ j ∈ Y, ∑ k ∈ Z, w i j k) = 1) :
    (∑ i ∈ X, ∑ j ∈ Y, ∑ k ∈ Z, f i * w i j k) = ∑ i ∈ X, f i := by
  apply sum_congr rfl
  intro i hi
  simp only [← mul_sum, hr i hi, mul_one]

omit [IsStrictOrderedRing K] in
theorem UnitOn.pairing (hw : UnitOn X Y Z E w) (f g h : V → K) :
    (∑ i ∈ X, ∑ j ∈ Y, ∑ k ∈ Z, (f i + g j + h k) * w i j k) =
      (∑ i ∈ X, f i) + (∑ j ∈ Y, g j) + ∑ k ∈ Z, h k := by
  have hc := row_sum Y X Z (fun j i k => w i j k) g hw.col
  rw [sum_comm (s := Y)] at hc
  have hs := row_sum Z X Y (fun k i j => w i j k) h hw.symb
  rw [sum_comm (s := Z)] at hs
  simp only [add_mul, sum_add_distrib, row_sum X Y Z w f hw.row, hc]
  rw [← hs]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := Y)]

/-- A nonnegative sum of vertex potentials on each allowed triple, with
total value zero on the demand, forces zero weight at every strict triple. -/
theorem UnitOn.forced_zero (hw : UnitOn X Y Z E w) (f g h : V → K)
    (balance : (∑ i ∈ X, f i) + (∑ j ∈ Y, g j) + ∑ k ∈ Z, h k = 0)
    (bound : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, E i j k → 0 ≤ f i + g j + h k)
    {i j k : V} (hi : i ∈ X) (hj : j ∈ Y) (hk : k ∈ Z)
    (strict : 0 < f i + g j + h k) : w i j k = 0 := by
  let F := fun a b c => (f a + g b + h c) * w a b c
  have nn : ∀ a ∈ X, ∀ b ∈ Y, ∀ c ∈ Z, 0 ≤ F a b c := by
    intro a ha b hb c hc
    obtain ⟨hn, he⟩ := hw.support a ha b hb c hc
    by_cases e : w a b c = 0
    · simp [F, e]
    exact mul_nonneg (bound a ha b hb c hc (he e)) hn
  have total : (∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, F a b c) = 0 :=
    (hw.pairing f g h).trans balance
  have ri := (sum_eq_zero_iff_of_nonneg
    (fun a ha => sum_nonneg fun b hb => sum_nonneg (nn a ha b hb))).mp total i hi
  have cj := (sum_eq_zero_iff_of_nonneg
    (fun b hb => sum_nonneg (nn i hi b hb))).mp ri j hj
  have sk := (sum_eq_zero_iff_of_nonneg (nn i hi j hj)).mp cj k hk
  exact (mul_eq_zero.mp sk).resolve_left strict.ne'

variable [DecidableEq V]

/-- Characteristic function of two simultaneous permutations on the rows. -/
def matching (y z : V ≃ V) (i j k : V) : ℚ :=
  if j = y i then if k = z i then 1 else 0 else 0

theorem matching_unit (y z : V ≃ V) (hy : X.image y = Y) (hz : X.image z = Z)
    (ok : ∀ i ∈ X, E i (y i) (z i)) : UnitOn X Y Z E (matching y z) := by
  subst Y Z
  have ymem (i) (hi : i ∈ X) := mem_image_of_mem y hi
  have zmem (i) (hi : i ∈ X) := mem_image_of_mem z hi
  constructor
  · intro i hi j _ k _
    by_cases hj : j = y i
    · by_cases hk : k = z i
      · subst j k
        simp [matching, ok i hi]
      · simp [matching, hj, hk]
    · simp [matching, hj]
  · intro i hi
    simp [matching, sum_ite_irrel, ymem i hi, zmem i hi]
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    rw [sum_eq_single_of_mem i hi]
    · simp [matching, zmem i hi]
    intro t _ hne
    simp [matching, Ne.symm hne]
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    rw [sum_eq_single_of_mem i hi]
    · simp [matching, ymem i hi]
    intro t _ hne
    simp [matching, Ne.symm hne]

theorem matching_residue [Fintype V] (e : V ≃ V) (T : Finset V) :
    (univ \ T).image e = univ \ T.image e := by
  rw [image_sdiff _ _ e.injective, image_univ_of_surjective e.surjective]

end Primrose.Sharp
