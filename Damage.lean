module

public import Board

@[expose] public section

/-! Physical damage is represented by a predicate. It can always be restricted
to surviving original edges. The degree counts here already count every
listed deletion, including a deletion outside that box if one is listed. -/
namespace Primrose.Damage
open Finset Ten
variable {I V : Type}
def empty : I → V → V → Prop := fun _ _ _ => False

variable [Fintype I] [Fintype V]
def budget (R : I → V → V → Prop) (u : ℕ) : Prop := by
  classical
  exact (∀ i, (univ.filter fun p : V × V => R i p.1 p.2).card ≤ u) ∧
    (∀ j, (univ.filter fun p : I × V => R p.1 j p.2).card ≤ u) ∧
    (∀ k, (univ.filter fun p : I × V => R p.1 p.2 k).card ≤ u)
variable [DecidableEq I] [AddCommGroup V] [DecidableEq V]
def signed (a : I → V) (S : I → Finset V) (T : Finset I) (y z : I → V)
    (R : I → V → V → Prop) : Prop :=
  ∃ w : I → V → V → ℤ,
    (∀ i b c, w i b c ≠ 0 →
      i ∉ T ∧ b ∉ T.image y ∧ c ∉ T.image z ∧ offset a i b c ∈ S i ∧ ¬ R i b c) ∧
    (∀ i, (∑ b, ∑ c, w i b c) = if i ∈ T then 0 else 1) ∧
    (∀ b, (∑ i, ∑ c, w i b c) = if b ∈ T.image y then 0 else 1) ∧
    (∀ c, (∑ i, ∑ b, w i b c) = if c ∈ T.image z then 0 else 1)

def positive (a : I → V) (S : I → Finset V) (T : Finset I) (y z : I → V)
    (R : I → V → V → Prop) : Prop :=
    let X := univ \ T
    let Y := univ \ T.image y
    let Z := univ \ T.image z
    ∃ w : I → V → V → ℚ,
      (∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z,
        (member a S i j k ∧ ¬ R i j k → 0 < w i j k) ∧
        (¬ (member a S i j k ∧ ¬ R i j k) → w i j k = 0)) ∧
      (∀ i ∈ X, (∑ j ∈ Y, ∑ k ∈ Z, w i j k) = 1) ∧
      (∀ j ∈ Y, (∑ i ∈ X, ∑ k ∈ Z, w i j k) = 1) ∧
      (∀ k ∈ Z, (∑ i ∈ X, ∑ j ∈ Y, w i j k) = 1)

omit [DecidableEq I] [DecidableEq V] [AddCommGroup V] in
theorem zero_budget : budget (empty : I → V → V → Prop) 0 := by
  classical
  unfold budget
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
    rw [Nat.le_zero,card_eq_zero] <;>
    exact eq_empty_of_forall_notMem (fun _ h => (mem_filter.mp h).2)

theorem zero_signed (a : I → V) (S : I → Finset V) (T : Finset I) (y z : I → V) :
    signed a S T y z empty ↔ Ten.signed a S T y z := by simp [signed,Ten.signed,empty]

theorem zero_positive (a : I → V) (S : I → Finset V) (T : Finset I) (y z : I → V)
    (h : positive a S T y z empty) :
    fractional true a S (univ \ T) (univ \ T.image y) (univ \ T.image z) := by
  obtain ⟨w,hw,h⟩ := h
  refine ⟨w,?_,h⟩
  intro i hi j hj k hk
  have ht := hw i hi j hj k hk
  simp only [empty,not_false_eq_true,and_true] at ht
  by_cases ha : member a S i j k
  · exact ⟨(ht.1 ha).le,fun _ => ha,fun _ _ => ht.1 ha⟩
  · rw [ht.2 ha]
    exact ⟨le_rfl,fun h => False.elim (h rfl),fun _ h => False.elim (ha h)⟩
end Primrose.Damage
