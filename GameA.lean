module

public import Damage
public import Hall

@[expose] public section

namespace Primrose
open Finset Ten
variable {I V : Type} [DecidableEq I] [AddCommGroup V]

def canA (S : I → Finset V) : ℕ → Finset I → V → Prop
  | 0, s, L => L ∈ generated S s
  | n+1,s,L => L ∈ generated S s ∧ ∀ i ∈ s, ∃ u ∈ S i, canA S n (s.erase i) (L-u)
end Primrose
