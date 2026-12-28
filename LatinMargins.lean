module

public import General
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Page 3. Latin supports and the triplex construction

A Latin support has exactly one completion of every pair in different
parts. A triplex is a subset of its physical triples with three occurrences
of every vertex. Its existence is a hypothesis.
-/
namespace Primrose.Bounds.Latin
open Finset Classical

variable {I R : Type} {L H P : I → I → I → Prop}

/-- One completion per row-column, row-symbol and column-symbol pair. -/
def square (L : I → I → I → Prop) : Prop :=
  (∀ i j, ∃! k, L i j k) ∧ (∀ i k, ∃! j, L i j k) ∧ (∀ j k, ∃! i, L i j k)

theorem complete (hL : square L) : Host.complete L :=
  ⟨fun i j => (hL.1 i j).exists, fun i k => (hL.2.1 i k).exists,
    fun j k => (hL.2.2 j k).exists⟩

variable [Fintype I]

/-- Each vertex equation sums over the other two coordinates. -/
def margins [AddCommMonoid R] (w : I → I → I → R) (d : R) : Prop :=
  (∀ i, (∑ j, ∑ k, w i j k) = d) ∧
  (∀ j, (∑ i, ∑ k, w i j k) = d) ∧
  (∀ k, (∑ i, ∑ j, w i j k) = d)

noncomputable def indicator [Zero R] (H : I → I → I → Prop) (r : R) (i j k : I) : R :=
  if H i j k then r else 0

/-- The indicator takes only values 0 and 1, so the triplex has no repeats. -/
def triplex (L P : I → I → I → Prop) : Prop :=
  (∀ i j k, P i j k → L i j k) ∧ margins (indicator P (1 : ℤ)) 3

theorem indicator_total [Semiring R] (H : I → I → I → Prop) (r : R) :
    (∑ i, ∑ j, ∑ k, indicator H r i j k) = (Host.edges H).card * r := by
  rw [Host.edges, ← nsmul_eq_mul, ← sum_const, sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, indicator]

theorem unique_sum [AddCommMonoid R] {p : I → Prop} (hp : ∃! i, p i) (x : R) :
    (∑ i, if p i then x else 0) = x := by
  obtain ⟨a, ha, hu⟩ := hp
  have he : ∀ i, p i ↔ i = a := fun i => ⟨hu i, fun h => h.symm ▸ ha⟩
  simp [he]

theorem edges_count (hL : square L) : (Host.edges L).card = Fintype.card I ^ 2 := by
  have hh := indicator_total L (1 : ℕ)
  simp only [indicator, Nat.cast_id, mul_one] at hh
  rw [← hh]
  simp_rw [fun i j => unique_sum (hL.1 i j) (1 : ℕ)]
  simp [sq]

section Linear
variable [Semiring R]

/-- Give a Latin edge the sum of three vertex contributions. -/
noncomputable def linear (L : I → I → I → Prop) (a b c : I → R) (i j k : I) : R :=
  if L i j k then a i + b j + c k else 0

private theorem plane {D : I → I → Prop} (hj : ∀ j, ∃! k, D j k)
    (hk : ∀ k, ∃! j, D j k) (x : R) (b c : I → R) :
    (∑ j, ∑ k, if D j k then x + b j + c k else 0) =
      Fintype.card I * x + (∑ j, b j) + ∑ k, c k := by
  have hd (j k : I) : (if D j k then x + b j + c k else 0) =
      (if D j k then x + b j else 0) + (if D j k then c k else 0) := by
    by_cases h : D j k <;> simp [h]
  simp_rw [hd, sum_add_distrib]
  congr 1
  · simp_rw [fun j => unique_sum (hj j) (x + b j)]
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  · rw [sum_comm]
    exact sum_congr rfl fun k _ => unique_sum (hk k) (c k)

/-- In each of the three orientations the other two parts occur once each. -/
theorem linear_margins (hL : square L) (a b c : I → R) :
    (∀ i, (∑ j, ∑ k, linear L a b c i j k) =
      Fintype.card I * a i + (∑ j, b j) + ∑ k, c k) ∧
    (∀ j, (∑ i, ∑ k, linear L a b c i j k) =
      Fintype.card I * b j + (∑ i, a i) + ∑ k, c k) ∧
    (∀ k, (∑ i, ∑ j, linear L a b c i j k) =
      Fintype.card I * c k + (∑ i, a i) + ∑ j, b j) := by
  refine ⟨fun i => plane (hL.1 i) (hL.2.1 i) (a i) b c, ?_, ?_⟩
  · intro j
    rw [← plane (D := fun i k => L i j k) (fun i => hL.1 i j) (hL.2.2 j) (b j) a c]
    simp only [linear, add_comm (b j)]
  · intro k
    rw [← plane (D := fun i j => L i j k) (fun i => hL.2.1 i k)
      (fun j => hL.2.2 j k) (c k) a b]
    have he (i j : I) : c k + a i + b j = a i + b j + c k := by ac_rfl
    simp only [linear, he]

end Linear

variable [DecidableEq I]

def pulse (r i : I) : ℤ := if i = r then 1 else 0

private theorem sum_pulse (r : I) : ∑ i, pulse r i = 1 := by simp [pulse]

/-- Add the three stars with multiplicity, then subtract m copies of the
single chosen edge. The second term is supported on that triple alone. -/
noncomputable def correction (L : I → I → I → Prop) (r s t i j k : I) : ℤ :=
  linear L (pulse r) (pulse s) (pulse t) i j k -
    Fintype.card I * pulse r i * pulse s j * pulse t k

theorem correction_two (hL : square L) (r s t : I) :
    margins (correction L r s t) 2 := by
  obtain ⟨hr, hc, hs⟩ := linear_margins hL (pulse r) (pulse s) (pulse t)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [correction, sum_sub_distrib, hr, ← mul_sum, sum_pulse, mul_one]
    ring
  · intro j
    simp only [correction, sum_sub_distrib, hc, ← mul_sum, ← sum_mul, sum_pulse, mul_one]
    ring
  · intro k
    simp only [correction, sum_sub_distrib, hs, ← mul_sum, ← sum_mul, sum_pulse, mul_one]
    ring

theorem correction_supported {r s t i j k : I} (he : L r s t) (hn : ¬ L i j k) :
    correction L r s t i j k = 0 := by
  by_cases hi : i = r
  · by_cases hj : j = s
    · have hk : k ≠ t := fun h => hn (by rwa [hi, hj, h])
      simp [correction, linear, hn, pulse, hk]
    · simp [correction, linear, hn, pulse, hj]
  · simp [correction, linear, hn, pulse, hi]

/-- Triplex minus the margin-two vector is integral and vanishes off L. -/
theorem signed_unit (hL : square L) (hp : triplex L P) {r s t : I} (he : L r s t) :
    Host.signed L ∅ id id := by
  let w := fun i j k => indicator P (1 : ℤ) i j k - correction L r s t i j k
  obtain ⟨hr, hc, hs⟩ := hp.2
  obtain ⟨hr', hc', hs'⟩ := correction_two hL r s t
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro i j k hn
    have hl : L i j k := by
      by_contra h
      have hnp : ¬P i j k := fun h' => h (hp.1 _ _ _ h')
      simp [w, indicator, hnp, correction_supported he h] at hn
    simp [hl]
  · intro i
    simp [w, sum_sub_distrib, hr, hr']
  · intro j
    simp [w, sum_sub_distrib, hc, hc']
  · intro k
    simp [w, sum_sub_distrib, hs, hs']

/-- The old signed vector already has weight zero on every added edge. -/
theorem signed_mono (sub : ∀ i j k, L i j k → H i j k) (h : Host.signed L ∅ id id) :
    Host.signed H ∅ id id := by
  obtain ⟨w, hs, hm⟩ := h
  refine ⟨w, ?_, hm⟩
  intro i j k hn
  obtain ⟨hi, hj, hk, hL⟩ := hs i j k hn
  exact ⟨hi, hj, hk, sub _ _ _ hL⟩

end Primrose.Bounds.Latin
