module

public import Board
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

/-! A nonnegative rational unit-margin array on any residual board certifies
a distinct representative in each of the three bipartite projections. -/

namespace Primrose
open Finset

namespace Ten

/-- The support of a doubly stochastic rational table has a perfect matching.
Only finite carriers and equal sizes are required. -/
theorem bip_of_weights {I J : Type} {X : Finset I} {Y : Finset J} {E : I → J → Prop}
    (size : X.card = Y.card) (w : I → J → ℚ)
    (pos : ∀ i ∈ X, ∀ j ∈ Y, 0 ≤ w i j)
    (support : ∀ i ∈ X, ∀ j ∈ Y, w i j ≠ 0 → E i j)
    (row : ∀ i ∈ X, ∑ j ∈ Y, w i j = 1)
    (col : ∀ j ∈ Y, ∑ i ∈ X, w i j = 1) :
    bip X Y E := by
  classical
  let N : ↥X → Finset ↥Y := fun i => univ.filter (fun j => w i j ≠ 0)
  have r (i : ↥X) : ∑ j : ↥Y, w i j = 1 := by
    rw [univ_eq_attach, sum_attach Y (w i)]
    exact row i i.property
  have c (j : ↥Y) : ∑ i : ↥X, w i j = 1 := by
    rw [univ_eq_attach, sum_attach X (fun i => w i j)]
    exact col j j.property
  have hall (T : Finset ↥X) : T.card ≤ (T.biUnion N).card := by
    have h : (T.card : ℚ) ≤ ((T.biUnion N).card : ℚ) := by
      calc
        _ = ∑ i ∈ T, ∑ j : ↥Y, w i j := by
          simp only [r]
          simp
        _ = ∑ j ∈ T.biUnion N, ∑ i ∈ T, w i j := by
          rw [sum_comm]
          symm
          apply sum_subset (subset_univ _)
          intro j _ hj
          apply sum_eq_zero
          intro i hi
          by_contra hne
          exact hj (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hne⟩⟩)
        _ ≤ ∑ _j ∈ T.biUnion N, (1 : ℚ) := by
          refine sum_le_sum fun j _ => ?_
          rw [← c j]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ T)
            (fun i _ _ => pos i i.property j j.property)
        _ = _ := by simp
    exact_mod_cast h
  obtain ⟨f,hf,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have sizes : Fintype.card ↥X = Fintype.card ↥Y := by simp only [Fintype.card_coe,size]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,sizes⟩)
  exact ⟨e, fun i => support i i.property (f i) (f i).property (mem_filter.mp (mem i)).2⟩

/-- Project along the third coordinate by summing it out. -/
theorem shadow {I J K : Type} {X : Finset I} {Y : Finset J} {Z : Finset K}
    {E : I → J → K → Prop} (h : X.card = Y.card) (w : I → J → K → ℚ)
    (hv : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, 0 ≤ w i j k ∧ (w i j k ≠ 0 → E i j k))
    (row : ∀ i ∈ X, ∑ j ∈ Y, ∑ k ∈ Z, w i j k = 1)
    (col : ∀ j ∈ Y, ∑ i ∈ X, ∑ k ∈ Z, w i j k = 1) :
    bip X Y (fun i j => ∃ k ∈ Z, E i j k) := by
  apply bip_of_weights h (fun i j => ∑ k ∈ Z, w i j k) _ _ row col
  · exact fun i hi j hj => sum_nonneg (fun k hk => (hv i hi j hj k hk).1)
  · intro i hi j hj hn
    by_contra hnone
    apply hn
    apply sum_eq_zero
    intro k hk
    by_contra hne
    exact hnone ⟨k,hk,(hv i hi j hj k hk).2 hne⟩

end Ten

theorem fractional_pairTests {I V : Type} [AddCommGroup V] {a : I → V} {S : I → Finset V}
    {X : Finset I} {Y Z : Finset V} (hy : X.card = Y.card) (hz : X.card = Z.card)
    (hf : fractional false a S X Y Z) : pairTests a S X Y Z := by
  obtain ⟨w,hw,hr,hc,hs⟩ := hf
  refine ⟨?_,?_,?_⟩
  · apply Ten.shadow hy w _ hr hc
    exact fun i hi j hj k hk => ⟨(hw i hi j hj k hk).1, (hw i hi j hj k hk).2.1⟩
  · apply Ten.shadow hz (fun i k j => w i j k) _ _ hs
    · exact fun i hi k hk j hj => ⟨(hw i hi j hj k hk).1, (hw i hi j hj k hk).2.1⟩
    · intro i hi
      rw [sum_comm]
      exact hr i hi
  · apply Ten.shadow (hy.symm.trans hz) (fun j k i => w i j k)
    · exact fun j hj k hk i hi => ⟨(hw i hi j hj k hk).1, (hw i hi j hj k hk).2.1⟩
    · intro j hj
      rw [sum_comm]
      exact hc j hj
    · intro k hk
      rw [sum_comm]
      exact hs k hk

end Primrose
