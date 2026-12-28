module

public import Pivots
public import Pivot
public import Hall
public import PinsTen

@[expose] public section

namespace Primrose
open Finset Module Ten

variable {I V : Type} [DecidableEq I] [AddCommGroup V]
variable [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
variable {S : I → Finset V} {s : Finset I} {L : V} {i j : I}

/-- The final-pivot obstruction in the d−2 game. -/
theorem lemma8_rows (hz : ∀ k ∈ s, 0 ∈ S k) (hno : ¬ reach S s L)
    (hp : can S (finrank (ZMod 2) V - 2) s L)
    (hi : i ∈ special S s) (hj : j ∈ special S s) (ne : i ≠ j) :
    ∃ x : V, x ≠ 0 ∧ x ∈ lin (S i) ∧ x ∈ lin (S j) := by
  apply lemma8 hz hno _ hi hj ne
  rwa [special_card_of_can hz hno hp, Nat.sub_sub]

theorem lemma9_algebraic (hz : ∀ k ∈ s, 0 ∈ S k) (sat : saturated S s L)
    (hp : can S (finrank (ZMod 2) V - 2) s L)
    (hi : i ∈ special S s) (hj : j ∈ special S s) (ne : i ≠ j)
    (h3 : (S i).card = 3) : 5 ≤ (S j).card := by
  apply lemma9_rows hz sat _ hi hj ne h3
  rwa [special_card_of_can hz sat.1 hp, Nat.sub_sub]

theorem no_line (hz : ∀ k ∈ s, 0 ∈ S k) (hno : ¬ reach S s L)
    (hp : can S (finrank (ZMod 2) V - 2) s L)
    (hi : i ∈ special S s) : 3 ≤ (S i).card := by
  have hh := (mem_filter.mp hi).2
  by_contra h
  obtain ⟨x,hx,miss⟩ := last_gap hz hno (by
    rwa [special_card_of_can hz hno hp, Nat.sub_sub]) hi
  exact miss (two_point_span (hz _ (mem_filter.mp hi).1) (by omega) x hx)

/-- In the presence of a ternary allowance the total excess is at least 4t−2. -/
theorem with_three (hz : ∀ k ∈ s, 0 ∈ S k) (sat : saturated S s L)
    (hp : can S (finrank (ZMod 2) V - 2) s L)
    (hi : i ∈ special S s) (h3 : (S i).card = 3) :
    s.card + 4 * (special S s).card ≤ (∑ j ∈ s, (S j).card) + 2 := by
  have hm := (mem_filter.mp hi).1
  have h₁ := Ten.sum_count (s := s.erase i) (S := S) (d := 4)
    (fun _ h => hz _ (mem_of_mem_erase h)) (by
      intro j hj
      rw [special_erase] at hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      exact lemma9_algebraic hz sat hp hi hj hne.symm h3)
  rw [special_erase] at h₁
  have h₂ := sum_erase_add s (fun i => (S i).card) hm
  have h₃ := card_erase_add_one hi
  have h₄ := card_erase_add_one hm
  omega

def strategicExcess (d : ℕ) : ℕ := if d = 2 then 2 else 3 * (d-1)

/-- Part 1, lower bound in offset counts, including d=2. -/
theorem strategic_lower (hz : ∀ k ∈ s, 0 ∈ S k) (sat : saturated S s L)
    (hp : can S (finrank (ZMod 2) V - 2) s L)
    (hd : 2 ≤ finrank (ZMod 2) V) :
    s.card + strategicExcess (finrank (ZMod 2) V) ≤ ∑ j ∈ s, (S j).card := by
  have ht := special_card_of_can hz sat.1 hp
  have small := Ten.sum_count (d := 2) hz (fun _ h => no_line hz sat.1 hp h)
  unfold strategicExcess
  split
  · omega
  by_cases any : ∃ j ∈ special S s, (S j).card = 3
  · obtain ⟨k,hk,h3⟩ := any
    have bound := with_three hz sat hp hk h3
    omega
  · have bound := Ten.sum_count (d := 3) hz (by
      intro j hj
      have h := no_line hz sat.1 hp hj
      by_contra h'
      exact any ⟨j,hj,by omega⟩)
    omega

/-- Ancillary uniqueness of the list sizes at equality for d ≥ 4. -/
theorem minimizer_four (hz : ∀ k ∈ s, 0 ∈ S k) (sat : saturated S s L)
    (hp : can S (finrank (ZMod 2) V - 2) s L)
    (hd : 4 ≤ finrank (ZMod 2) V)
    (he : ∑ j ∈ s, (S j).card = s.card + 3*(finrank (ZMod 2) V - 1))
    (hi : i ∈ special S s) : (S i).card = 4 := by
  have ht := special_card_of_can hz sat.1 hp
  have hmin : ∀ k ∈ special S s, 4 ≤ (S k).card := by
    intro k hk
    have b := no_line hz sat.1 hp hk
    by_contra h
    have bound := with_three hz sat hp hk (by omega)
    omega
  have hm := (mem_filter.mp hi).1
  have rest := Ten.sum_count (s := s.erase i) (S := S) (d := 3)
    (fun _ h => hz _ (mem_of_mem_erase h)) (by
      intro j hj
      rw [special_erase] at hj
      exact hmin j (mem_of_mem_erase hj))
  rw [special_erase] at rest
  have a := hmin _ hi
  have b := sum_erase_add s (fun i => (S i).card) hm
  have c := card_erase_add_one hi
  have d := card_erase_add_one hm
  omega

end Primrose
