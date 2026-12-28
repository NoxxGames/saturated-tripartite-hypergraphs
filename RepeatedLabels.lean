module

public import General
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! # Section 7. The six-vertex chart with repeated labels

An admissible list can attain the charge without any covering by physical
pairs. The upper bound counts pairs separately at each column label.
-/
namespace Primrose.Bounds
open Finset

section Multiplicities
variable {I G : Type} [Fintype I] [AddCommGroup G]

/-- Necessity survives arbitrary label repetitions in either part. -/
theorem matching_reaches_charge {a Y Z : I → G} {S : I → Finset G}
    (h : ∃ y z : I ≃ I, ∀ i, Host.chart a Y Z S i (y i) (z i)) :
    reach S univ (Host.charge a Y Z) := by
  obtain ⟨y, z, h⟩ := h
  refine ⟨fun i => Z (z i) - Y (y i) - a i, fun i _ => h i, ?_⟩
  rw [sum_sub_distrib, sum_sub_distrib, z.sum_comp Z, y.sum_comp Y, Host.charge]

/-- Sizes attained by disjoint physical pairs with a fixed difference d. -/
def pairSizes (Y Z : I → G) (d : G) : Set ℕ :=
  {n | ∃ (T : Finset I) (y z : I → I), T.card = n ∧
    Set.InjOn y ↑T ∧ Set.InjOn z ↑T ∧ ∀ i ∈ T, Z (z i) - Y (y i) = d}

variable [DecidableEq G] [Fintype G]

def multiplicity (Y : I → G) (g : G) : ℕ := (univ.filter fun j => Y j = g).card

def pairCapacity (Y Z : I → G) (d : G) : ℕ :=
  ∑ g, min (multiplicity Y g) (multiplicity Z (g + d))

/-- For each g, the physical pairs inject into both of the relevant fibers. -/
theorem pair_capacity_upper {Y Z : I → G} {d : G} {n : ℕ}
    (h : n ∈ pairSizes Y Z d) : n ≤ pairCapacity Y Z d := by
  obtain ⟨T, y, z, rfl, hy, hz, hd⟩ := h
  have count : T.card = ∑ g, (T.filter fun i => Y (y i) = g).card := by
    simpa only [sum_const, smul_eq_mul, mul_one] using
      (sum_fiberwise T (fun i => Y (y i)) (fun _ => (1 : ℕ))).symm
  rw [count, pairCapacity]
  refine sum_le_sum fun g _ => le_min ?_ ?_
  · refine card_le_card_of_injOn y ?_ (hy.mono (filter_subset _ _))
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · refine card_le_card_of_injOn z ?_ (hz.mono (filter_subset _ _))
    intro i hi
    obtain ⟨hit, hg⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [sub_eq_iff_eq_add.mp (hd i hit), hg, add_comm]

end Multiplicities

namespace Repeated

/-- Both parts have six physical positions with the same label sequence. -/
def labels : Fin 6 → ZMod 4 := ![0, 0, 1, 1, 2, 3]

def base : Fin 6 → ZMod 4 := fun _ => 0

/-- The sixth row is unrestricted. The first five require difference two. -/
def allowances (i : Fin 6) : Finset (ZMod 4) := if i = 5 then univ else {2}

def board : Fin 6 → Fin 6 → Fin 6 → Prop := Host.chart base labels labels allowances

theorem constrained {i j k : Fin 6} (hi : i ≠ 5) :
    board i j k ↔ labels k - labels j = 2 := by
  simp [board, Host.chart, base, allowances, hi]

theorem free (j k : Fin 6) : board 5 j k := by
  simp [board, Host.chart, allowances]

theorem complete : Host.complete board := by
  have onto : Function.Surjective labels := by
    unfold Function.Surjective
    decide
  refine ⟨?_, ?_, fun j k => ⟨5, free j k⟩⟩
  · intro i j
    obtain ⟨k, hk⟩ := onto (2 + labels j)
    refine ⟨k, ?_⟩
    by_cases hi : i = 5
    · exact hi ▸ free j k
    · rw [constrained hi, hk, add_sub_cancel_right]
  · intro i k
    obtain ⟨j, hj⟩ := onto (labels k - 2)
    refine ⟨j, ?_⟩
    by_cases hi : i = 5
    · exact hi ▸ free j k
    · rw [constrained hi, hj, sub_sub_cancel]

theorem six_twos : (∀ i, (2 : ZMod 4) ∈ allowances i) ∧
    (∑ _ : Fin 6, (2 : ZMod 4)) = 0 ∧ Host.charge base labels labels = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 5 <;> simp [allowances, hi]
  · rw [sum_const, card_univ, Fintype.card_fin]
    decide
  · simp [Host.charge, base]

theorem reaches : reach allowances univ (Host.charge base labels labels) := by
  obtain ⟨ha, hs, hc⟩ := six_twos
  exact ⟨fun _ => 2, fun i _ => ha i, hs.trans hc.symm⟩

theorem capacity : pairCapacity labels labels 2 = 4 := by
  decide

/-- On positions 0,2,4,5 exchange 0 with 4 and 2 with 5. -/
theorem four_pairs : 4 ∈ pairSizes labels labels 2 := by
  let z : Fin 6 → Fin 6 := ![4, 1, 5, 3, 0, 2]
  have invol : Function.Involutive z := by
    unfold Function.Involutive z
    decide
  refine ⟨{0, 2, 4, 5}, id, z, by decide, Function.injective_id.injOn,
    invol.injective.injOn, ?_⟩
  unfold z
  decide

theorem max_four : IsGreatest (pairSizes labels labels 2) 4 := by
  refine ⟨four_pairs, fun _ h => ?_⟩
  exact (pair_capacity_upper h).trans_eq capacity

theorem no_matching : ¬ ∃ y z : Fin 6 ≃ Fin 6, ∀ i, board i (y i) (z i) := by
  rintro ⟨y, z, hm⟩
  have h5 : 5 ∈ pairSizes labels labels 2 := by
    refine ⟨univ.erase 5, y, z, ?_, y.injective.injOn, z.injective.injOn, ?_⟩
    · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    · exact fun i hi => (constrained (mem_erase.mp hi).1).mp (hm i)
  exact (by decide : ¬ (5 : ℕ) ≤ 4) (max_four.2 h5)

theorem counterexample : Host.complete board ∧
    reach allowances univ (Host.charge base labels labels) ∧
    pairCapacity labels labels 2 = 4 ∧ IsGreatest (pairSizes labels labels 2) 4 ∧
    ¬ ∃ y z : Fin 6 ≃ Fin 6, ∀ i, board i (y i) (z i) :=
  ⟨complete, reaches, capacity, max_four, no_matching⟩

end Repeated
end Primrose.Bounds
