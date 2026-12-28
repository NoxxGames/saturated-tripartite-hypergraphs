module

public import Model
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Residual neutral-incidence estimates used for the no-extra-damage case.
   Variables on all three parts are rational. X,Y,Z name surviving vertices. -/
namespace Primrose
open Finset

def Estimates {I V : Type} [AddCommGroup V] [DecidableEq V]
    (a : I → V) (X : Finset I) (Y Z : Finset V) (n r : ℕ) : Prop :=
  ∀ (p : I → ℚ) (q w : V → ℚ) (c : ℚ), 0 ≤ c →
    (∀ i, -c ≤ p i ∧ p i ≤ 1+c) →
    (∀ j, -c ≤ q j ∧ q j ≤ 1+c) →
    (∀ k, -c ≤ w k ∧ w k ≤ 1+c) →
    (∀ i ∈ X, let t := (n:ℚ)*p i + (∑ j ∈ Y, q j) + (∑ k ∈ Z, w k) -
       (∑ j ∈ Y, ∑ k ∈ Z, if k = a i + j then p i + q j + w k else 0); -(3*((r:ℚ)+1))*c ≤ t ∧ t ≤ 3*((r:ℚ)+1)*(1+c)) ∧
    (∀ j ∈ Y, let t := (n:ℚ)*q j + (∑ i ∈ X, p i) + (∑ k ∈ Z, w k) -
       (∑ i ∈ X, ∑ k ∈ Z, if k = a i + j then p i + q j + w k else 0); -1 - 3*((r:ℚ)+1)*c ≤ t ∧ t ≤ 3*((r:ℚ)+1)*(1+c)) ∧
    (∀ k ∈ Z, let t := (n:ℚ)*w k + (∑ i ∈ X, p i) + (∑ j ∈ Y, q j) -
       (∑ i ∈ X, ∑ j ∈ Y, if k = a i + j then p i + q j + w k else 0); -1 - 3*((r:ℚ)+1)*c ≤ t ∧ t ≤ 3*((r:ℚ)+1)*(1+c))
end Primrose
