module

public import GameA

@[expose] public section

/-! A general balanced tripartite support. Each part has the same index
type I. Equal indices in different roles are distinct vertices. -/
namespace Primrose.Host
open Finset
variable {I : Type}

def legal (H : I → I → I → Prop) (T : Finset I) (y z : I → I) : Prop :=
  Set.InjOn y (T : Set I) ∧ Set.InjOn z (T : Set I) ∧ ∀ i ∈ T, H i (y i) (z i)

def sat (H : I → I → I → Prop) : Prop :=
  (¬ ∃ y z : I ≃ I, ∀ i, H i (y i) (z i)) ∧
  ∀ (i b c : I), ¬H i b c → ∃ y z : I ≃ I, ∀ j, H j (y j) (z j) ∨ (j=i ∧ y j=b ∧ z j=c)

def complete (H : I → I → I → Prop) : Prop :=
  (∀ i j, ∃ k, H i j k) ∧ (∀ i k, ∃ j, H i j k) ∧ (∀ j k, ∃ i, H i j k)

variable [Fintype I] [DecidableEq I]

open Classical in
noncomputable def edges (H : I → I → I → Prop) : Finset (I × I × I) :=
  univ.filter (fun p => H p.1 p.2.1 p.2.2)

def signed (H : I → I → I → Prop) (T : Finset I) (y z : I → I) : Prop :=
  ∃ w : I → I → I → ℤ,
    (∀ i b c, w i b c ≠ 0 → i ∉ T ∧ b ∉ T.image y ∧ c ∉ T.image z ∧ H i b c) ∧
    (∀ i, (∑ b, ∑ c, w i b c) = if i ∈ T then 0 else 1) ∧
    (∀ b, (∑ i, ∑ c, w i b c) = if b ∈ T.image y then 0 else 1) ∧
    (∀ c, (∑ i, ∑ b, w i b c) = if c ∈ T.image z then 0 else 1)

def fractional (strict : Bool) (H : I → I → I → Prop) (X Y Z : Finset I) : Prop :=
  ∃ w : I → I → I → ℚ,
    (∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, 0 ≤ w i j k ∧
      (w i j k ≠ 0 → H i j k) ∧ (strict=true → H i j k → 0 < w i j k)) ∧
    (∀ i ∈ X, (∑ j ∈ Y, ∑ k ∈ Z, w i j k) = 1) ∧
    (∀ j ∈ Y, (∑ i ∈ X, ∑ k ∈ Z, w i j k) = 1) ∧
    (∀ k ∈ Z, (∑ i ∈ X, ∑ j ∈ Y, w i j k) = 1)

def pairTests (H : I → I → I → Prop) (X Y Z : Finset I) : Prop :=
    bip X Y (fun i j => ∃ k ∈ Z, H i j k) ∧
    bip X Z (fun i k => ∃ j ∈ Y, H i j k) ∧
    bip Y Z (fun j k => ∃ i ∈ X, H i j k)

def test (H : I → I → I → Prop) : ℕ → Finset I → (I → I) → (I → I) → Prop
  | 0,T,y,z =>
    signed H T y z ∧ fractional false H (univ \ T) (univ \ T.image y) (univ \ T.image z) ∧
    pairTests H (univ \ T) (univ \ T.image y) (univ \ T.image z)
  | n+1,T,y,z =>
    let reply := fun i j k => i ∉ T ∧ j ∉ T.image y ∧ k ∉ T.image z ∧
        H i j k ∧ test H n (insert i T) (Function.update y i j) (Function.update z i k)
    (∀ i, i ∉ T → ∃ j k, reply i j k) ∧
    (∀ j, j ∉ T.image y → ∃ i k, reply i j k) ∧
    (∀ k, k ∉ T.image z → ∃ i j, reply i j k)

def passes (H : I → I → I → Prop) (n : ℕ) : Prop := test H n ∅ id id
def certs (H : I → I → I → Prop) (k : ℕ) : Prop :=
  ∀ (T : Finset I), T.card ≤ k → ∀ y z, legal H T y z →
    signed H T y z ∧ fractional true H (univ \ T) (univ \ T.image y) (univ \ T.image z)

variable {G : Type} [AddCommGroup G]

def chart (a c z : I → G) (S : I → Finset G) (i j k : I) : Prop :=
  z k - c j - a i ∈ S i

def charge (a c z : I → G) : G := (∑ i, z i) - (∑ i,c i) - ∑ i,a i

def copies [DecidableEq G] (a : I → G) (p : ℕ) : Prop :=
  (∀ g, (univ.filter fun i => a i=g).card ≤ 2) ∧
  ∃ B : Finset I, B.card ≤ p ∧ Set.InjOn a ↑(univ \ B)
end Primrose.Host
