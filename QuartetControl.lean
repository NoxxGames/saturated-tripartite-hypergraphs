module

public import StrategySampling

@[expose] public section

/-!
# The two labelled quartet controls from §5

The six-bit words use the low-bit-first binary convention and bitwise XOR.
Here we certify the classification of the 256 words in each placement and
the arithmetic of the short overlap formula of Sampling.md. Its general
derivation is given in that document. The all-width signed theorem and the
bijection on physical choices are independent of this numerical control.
-/

namespace Primrose.Quartet

def value (b s i : ℕ) : ℕ :=
  b ^^^ (if i == 0 then 0 else if i == 1 then 16 else if i == 2 then s else s ^^^ 32)

def same (i j k l : ℕ) : Bool :=
  ((i < 2 && j < 2 && k < 2 && l < 2) || (2 ≤ i && 2 ≤ j && 2 ≤ k && 2 ≤ l))

/-- 0: affine-independent. 1: distinct with zero XOR. 2: duplicate
in the last position of the reordered sample. 3: bad prefix. -/
def kind (a b c d : ℕ) : ℕ :=
  if a == b || a == c || b == c then 3
  else if a == d || b == d || c == d then 2
  else if (a ^^^ b ^^^ c ^^^ d) == 0 then 1 else 0

/-- Reorder (1,2,3,4) as (1,3,4,2) only for counting completed histories. -/
def classAt (u v w i j k l : ℕ) : ℕ :=
  kind (value 16 1 i) (value v 4 k) (value w 8 l) (value u 2 j)

def four (f : ℕ → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3

/-- Sum over all independent choices of one of four values in each row. -/
def full (f : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  four fun i => four fun j => four fun k => four fun l => f i j k l

def cells (u v w t : ℕ) (accept : Bool) : ℕ :=
  full fun i j k l =>
    if classAt u v w i j k l == t && (same i j k l == accept) then 1 else 0

/-- The low words are all disjoint and there is no four-term dependence. -/
theorem independent :
    ∀ i j k l : Fin 4, classAt 6 9 47 i j k l = 0 := by
  decide +kernel

theorem distinct_prefix :
    ∀ i j k l : Fin 4, classAt 1 2 3 i j k l < 3 := by
  decide +kernel

theorem first_cells :
    cells 6 9 47 0 true = 32 ∧ cells 6 9 47 0 false = 224 := by
  decide +kernel

theorem second_cells :
    cells 1 2 3 0 true = 24 ∧ cells 1 2 3 0 false = 192 ∧
    cells 1 2 3 1 true = 8 ∧ cells 1 2 3 1 false = 0 ∧
    cells 1 2 3 2 true = 0 ∧ cells 1 2 3 2 false = 32 := by
  decide +kernel

def threeCount (m : ℕ) := m * ((m-2)*(m-4)+2)
def fourCount (m t : ℕ) :=
  (m-6)*threeCount m +
    if t == 2 then threeCount m + 2*m*(m-3) else 6*m*(m-4+t)

theorem overlap_totals :
    threeCount 64 = 238208 ∧
    fourCount 64 0 = 13839104 ∧ fourCount 64 1 = 13839488 ∧ fourCount 64 2 = 14062080 ∧
    32*fourCount 64 0 * 8 = 256*fourCount 64 0 ∧
    24*fourCount 64 0 + 8*fourCount 64 1 = 442854400 ∧
    216*fourCount 64 0 + 8*fourCount 64 1 + 32*fourCount 64 2 = 3549948928 ∧
    442854400 * 8 ≠ 3549948928 := by
  decide

end Primrose.Quartet
