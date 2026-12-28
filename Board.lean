module

public import PhysicalTen

@[expose] public section

/-! The actual residual board and the two separate acceptance conditions.
A support relation on each pair of the three surviving parts must have
a perfect bipartite matching. We state these tests explicitly. -/
namespace Primrose
open Finset Ten

def bip {I J : Type} (X : Finset I) (Y : Finset J) (E : I → J → Prop) : Prop :=
  ∃ f : (↥X) ≃ (↥Y), ∀ i : ↥X, E i (f i)

variable {I V : Type} [AddCommGroup V] [DecidableEq V]

def member (a : I → V) (S : I → Finset V) (i : I) (j k : V) : Prop :=
  offset a i j k ∈ S i

def fractional (strict : Bool) (a : I → V) (S : I → Finset V)
    (X : Finset I) (Y Z : Finset V) : Prop :=
  ∃ w : I → V → V → ℚ,
    (∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z,
       0 ≤ w i j k ∧ (w i j k ≠ 0 → member a S i j k) ∧
       (strict = true → member a S i j k → 0 < w i j k)) ∧
    (∀ i ∈ X, (∑ j ∈ Y, ∑ k ∈ Z, w i j k) = 1) ∧
    (∀ j ∈ Y, (∑ i ∈ X, ∑ k ∈ Z, w i j k) = 1) ∧
    (∀ k ∈ Z, (∑ i ∈ X, ∑ j ∈ Y, w i j k) = 1)

def pairTests (a : I → V) (S : I → Finset V)
    (X : Finset I) (Y Z : Finset V) : Prop :=
    bip X Y (fun i j => ∃ k ∈ Z, member a S i j k) ∧
    bip X Z (fun i k => ∃ j ∈ Y, member a S i j k) ∧
    bip Y Z (fun j k => ∃ i ∈ X, member a S i j k)

variable [Fintype I] [Fintype V] [DecidableEq I]

def basic (a : I → V) (S : I → Finset V)
    (T : Finset I) (y z : I → V) : Prop :=
    signed a S T y z ∧
    fractional false a S (univ \ T) (univ \ T.image y) (univ \ T.image z) ∧
    pairTests a S (univ \ T) (univ \ T.image y) (univ \ T.image z)

def test (a : I → V) (S : I → Finset V) :
    ℕ → Finset I → (I → V) → (I → V) → Prop
  | 0, T, y, z => basic a S T y z
  | n+1,T,y,z =>
    let reply := fun i j k => i ∉ T ∧ j ∉ T.image y ∧ k ∉ T.image z ∧
        member a S i j k ∧ test a S n (insert i T) (Function.update y i j) (Function.update z i k)
    (∀ i, i ∉ T → ∃ j k, reply i j k) ∧
    (∀ j, j ∉ T.image y → ∃ i k, reply i j k) ∧
    (∀ k, k ∉ T.image z → ∃ i j, reply i j k)

def accepts (a : I → V) (S : I → Finset V) (k : ℕ) : Prop :=
    test a S k ∅ (fun _ => 0) (fun _ => 0)

def positiveThrough (a : I → V) (S : I → Finset V) (k : ℕ) : Prop :=
    ∀ T : Finset I, T.card ≤ k → ∀ y z, legal a S T y z →
      fractional true a S (univ \ T) (univ \ T.image y) (univ \ T.image z)

def completePairs (a : I → V) (S : I → Finset V) : Prop :=
    (∀ i j, ∃ k, member a S i j k) ∧ (∀ i k, ∃ j, member a S i j k) ∧
    (∀ j k, ∃ i, member a S i j k)
end Primrose
