module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Tactic.Abel

@[expose] public section

/-! Binary allowance model for the two hypotheses in Theorem 2.
    'can' is the necessary row-only shadow of the full vertex game. -/
namespace Primrose
open Finset
variable {I V : Type} [DecidableEq I] [AddCommGroup V]

def reach (S : I → Finset V) (s : Finset I) (L : V) : Prop :=
  ∃ f : I → V, (∀ i ∈ s, f i ∈ S i) ∧ ∑ i ∈ s, f i = L

def saturated (S : I → Finset V) (s : Finset I) (L : V) : Prop :=
  ¬ reach S s L ∧ ∀ i ∈ s, ∀ u : V, u ∉ S i → reach S (s.erase i) (L - u)

def special (S : I → Finset V) (s : Finset I) : Finset I :=
  s.filter fun i => 1 < (S i).card

variable [Module (ZMod 2) V]

def space (S : I → Finset V) (s : Finset I) : Submodule (ZMod 2) V :=
  Submodule.span (ZMod 2) {x | ∃ i ∈ s, x ∈ S i}

def can (S : I → Finset V) : ℕ → Finset I → V → Prop
  | 0, s, L => L ∈ space S s
  | n + 1, s, L => L ∈ space S s ∧
      ∀ i ∈ s, ∃ u ∈ S i, can S n (s.erase i) (L - u)

end Primrose
