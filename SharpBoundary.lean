module

public import SharpPins
public import SharpTriple
public import SharpDimension
public import SharpEven
public import SharpSide32

@[expose] public section

/-! Single import for the requested lower examples. The main statements for
the two initial examples are Cyclic.uniform and Four.counterexample.
The additional examples are Two.counterexample, Five.counterexample,
Klein.counterexample (with two separate parity theorems), and Triple.counterexample.
The independent side-32 neutral bound is side32, also available via SharpSide32. -/
namespace Primrose.Sharp
open Finset Ten

namespace Two

theorem neutral_iff (i j k : V) : member base neutral i j k ↔ k = j := by
  simp [member, base, neutral, offset, sub_eq_zero]

/-- Every supported array has identical column and like-labelled symbol margins. -/
theorem equal_margins {K : Type} [AddCommMonoid K] (w : V → V → V → K)
    (hw : ∀ i j k, w i j k ≠ 0 → member base neutral i j k) (j : V) :
    (∑ i, ∑ k, w i j k) = ∑ i, ∑ b, w i b j := by
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem j (mem_univ _), sum_eq_single_of_mem j (mem_univ _)]
  · intro b _ hb
    by_contra h
    exact hb ((neutral_iff ..).mp (hw i b j h)).symm
  · intro k _ hk
    by_contra h
    exact hk ((neutral_iff ..).mp (hw i j k h))

/-- The rank obstruction already occurs with strict feasibility at side two. -/
theorem positive (y z : V → V) : Damage.positive base neutral ∅ y z Damage.empty := by
  simp only [Damage.positive, image_empty, sdiff_empty, Damage.empty, not_false_eq_true,
    and_true, neutral_iff]
  refine ⟨fun _ j k => if k = j then 1/2 else 0, ?_, ?_, ?_, ?_⟩
  · intro i _ j _ k _
    by_cases h : k = j <;> simp [h]
  · intro i _
    simp [ZMod.card]
  · intro j _
    simp [ZMod.card]
  · intro k _
    simp [ZMod.card]
end Two

namespace Klein

theorem live_nullity (r : ℕ) [NeZero r] :
    3 * (X r).card - Module.finrank ℝ (columns r) = 4 := by
  rw [X_size, exact_rank]
  have := NeZero.pos r
  omega

/-- One instance for every requested r. The parity-specific refinements
are OddCase.counterexample and EvenCase.counterexample. -/
theorem counterexample (r : ℕ) (hr : 2 ≤ r) :
    letI : NeZero r := ⟨by omega⟩
    ∃ (S : V r → Finset (V r)) (y z : V r → V r),
      Fintype.card (V r) = 4*r ∧ (pins r).card = r ∧
      (∀ i, 0 ∈ S i) ∧ legal id S (pins r) y z ∧
      Damage.budget (Damage.empty : V r → V r → V r → Prop) 0 ∧
      Damage.positive id S (pins r) y z Damage.empty ∧
      ¬ realRank id (pins r) y z Damage.empty ∧
      Placement r S y z ∧ Module.finrank ℝ (columns r) = 9*r - 4 := by
  let : NeZero r := ⟨by omega⟩
  have h : ∃ (S : V r → Finset (V r)) (y z : V r → V r), Placement r S y z := by
    by_cases he : Even r
    · exact ⟨EvenCase.offsets, id, id, EvenCase.placement r⟩
    · exact ⟨OddCase.neutral, OddCase.y, OddCase.z, OddCase.placement (Nat.not_even_iff_odd.mp he)⟩
  obtain ⟨S, y, z, hp⟩ := h
  exact ⟨S, y, z, side r, pin_size r, hp.zero, hp.legal, Damage.zero_budget, hp.positive,
    hp.rank, hp, exact_rank r⟩
end Klein

end Primrose.Sharp
