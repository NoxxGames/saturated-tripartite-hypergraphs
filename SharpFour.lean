module

public import SharpFourData

@[expose] public section

/-! The neutral support is covered by perfect matchings and supports a strictly
positive rational solution. With the four additional edges the same solution
remains nonnegative, and all four extra weights are necessarily zero. -/
namespace Primrose.Sharp.Four
open Finset Ten

noncomputable def weight (t : Fin 6) := matching (colPerm t) (symPerm t)

theorem weight_unit (t : Fin 6) : UnitOn univ univ univ live (weight t) :=
  matching_unit (colPerm t) (symPerm t)
    (image_univ_of_surjective (colPerm t).surjective)
    (image_univ_of_surjective (symPerm t).surjective)
    (fun i _ => (table t).2.2 i)

noncomputable def average (i j k : V) : ℚ := (∑ t, weight t i j k) / 6

private theorem avg_sum (w : Fin 6 → V → V → ℚ)
    (h : ∀ t, (∑ a, ∑ b, w t a b) = 1) :
    (∑ a, ∑ b, (∑ t, w t a b) / 6) = 1 := by
  simp only [div_eq_mul_inv, ← sum_mul]
  have e : (∑ a, ∑ b, ∑ t, w t a b) = ∑ t, ∑ a, ∑ b, w t a b := by
    rw [sum_comm (s := (univ : Finset (Fin 6)))]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [e]
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem avg_unit : UnitOn univ univ univ live average := by
  constructor
  · intro i hi j hj k hk
    have hw (t) := (weight_unit t).support i hi j hj k hk
    refine ⟨div_nonneg (sum_nonneg fun t _ => (hw t).1) (by norm_num), ?_⟩
    intro hn
    by_contra he
    have zero (t) : weight t i j k = 0 := by
      by_contra h
      exact he ((hw t).2 h)
    exact hn (by simp [average, zero])
  · exact fun i hi => avg_sum (fun t j k => weight t i j k) (fun t => (weight_unit t).row i hi)
  · exact fun j hj => avg_sum (fun t i k => weight t i j k) (fun t => (weight_unit t).col j hj)
  · exact fun k hk => avg_sum (fun t i j => weight t i j k) (fun t => (weight_unit t).symb k hk)

theorem avg_pos {i j k : V} (he : live i j k) : 0 < average i j k := by
  obtain ⟨t, rfl, rfl⟩ := (coverage i j k).mp he
  apply div_pos _ (by norm_num)
  apply sum_pos' (fun s _ => ((weight_unit s).support _ (mem_univ _) _ (mem_univ _)
    _ (mem_univ _)).1)
  refine ⟨t, mem_univ _, ?_⟩
  change 0 < matching (colPerm t) (symPerm t) i (colPerm t i) (symPerm t i)
  simp [matching]

theorem neutral_positive (y z : V → V) : Damage.positive base neutral ∅ y z cut := by
  simp only [Damage.positive, image_empty, sdiff_empty]
  refine ⟨average, ?_, avg_unit.row, avg_unit.col, avg_unit.symb⟩
  intro i hi j hj k hk
  exact ⟨avg_pos, fun hn => by
    by_contra h
    exact hn ((avg_unit.support i hi j hj k hk).2 h)⟩

theorem full_nonnegative : UnitOn univ univ univ support average := by
  refine ⟨?_, avg_unit.row, avg_unit.col, avg_unit.symb⟩
  intro i hi j hj k hk
  have h := avg_unit.support i hi j hj k hk
  exact ⟨h.1, fun hn => (support_iff ..).mpr (.inl (h.2 hn))⟩

def f : V → ℤ := four 0 (-1) 0 1
def g : V → ℤ := four 0 1 2 3
def h : V → ℤ := four 2 3 0 1

theorem relation : ∀ i j k, live i j k → f i + g j = h k := by
  unfold live member cut
  decide

theorem new_value : ∀ i j k, added i j k → f i + g j - h k = -1 := by
  unfold added
  decide

theorem unit_value : (∑ i, f i) + (∑ j, g j) - (∑ k, h k) = 0 := by decide

/-- Negate the paper's functional to put the strict side at +1. -/
theorem forced_zero {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {w : V → V → V → K} (hw : UnitOn univ univ univ support w)
    {i j k : V} (he : added i j k) : w i j k = 0 := by
  let F := fun i => -(f i : K)
  let G := fun j => -(g j : K)
  let H := fun k => (h k : K)
  have val (a b c : V) : F a + G b + H c = -((f a + g b - h c : ℤ) : K) := by
    simp only [F, G, H, Int.cast_sub, Int.cast_add]
    abel
  have bal : (∑ a, F a) + (∑ b, G b) + ∑ c, H c = 0 := by
    simp only [F, G, H, sum_neg_distrib, ← Int.cast_sum, ← Int.cast_neg, ← Int.cast_add]
    have e : -(∑ a, f a) + -(∑ b, g b) + ∑ c, h c = 0 := by linarith [unit_value]
    rw [e, Int.cast_zero]
  apply hw.forced_zero F G H bal _ (mem_univ _) (mem_univ _) (mem_univ _)
  · rw [val, new_value i j k he]
    simp
  intro a _ b _ c _ ha
  rw [val]
  rcases (support_iff ..).mp ha with old | extra
  · rw [relation a b c old, sub_self]
    simp
  · rw [new_value a b c extra]
    simp

theorem no_positive (y z : V → V) : ¬ Damage.positive base offsets ∅ y z cut := by
  simp only [Damage.positive, image_empty, sdiff_empty]
  rintro ⟨w, hw, hrow, hcol, hsym⟩
  have unit : UnitOn univ univ univ support w := by
    refine ⟨?_, hrow, hcol, hsym⟩
    intro i hi j hj k hk
    obtain ⟨pos, zero⟩ := hw i hi j hj k hk
    by_cases he : support i j k
    · exact ⟨(pos he).le, fun _ => he⟩
    · rw [zero he]
      exact ⟨le_rfl, fun h => (h rfl).elim⟩
  have he : added 1 0 2 := ⟨rfl, (zero_add _).symm⟩
  have hp := (hw 1 (mem_univ _) 0 (mem_univ _) 2 (mem_univ _)).1 ((added_exact ..).mp he).1
  exact hp.ne' (forced_zero unit he)

/-- With u = 1 this is side 3u+1. No vertices have been removed. -/
theorem counterexample :
    Fintype.card V = 3 * 1 + 1 ∧
    (∃ (e : V ≃ V) (b : V), ∀ i, i ≠ b → base i = e i) ∧
    (∀ i, 0 ∈ offsets i) ∧ (∀ i j k, cut i j k → member base neutral i j k) ∧
    Damage.budget cut 1 ∧ ¬ Damage.budget cut 0 ∧
    (survivors neutral).card = 14 ∧ (survivors offsets \ survivors neutral).card = 4 ∧
    UnitOn univ univ univ support average ∧
    ∀ y z, Damage.positive base neutral ∅ y z cut ∧ ¬ Damage.positive base offsets ∅ y z cut :=
  ⟨ZMod.card 4, near, contains_zero, cut_neutral, budget, not_zero_budget, fourteen,
   four_new, full_nonnegative, fun y z => ⟨neutral_positive y z, no_positive y z⟩⟩

end Primrose.Sharp.Four
