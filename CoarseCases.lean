module

public import CoarseBudget

@[expose] public section

/-! Finite arithmetic only on the coarse factors 3,4. The second factor
is left entirely symbolic in the subsequent theorems. -/

namespace Primrose.SignedPart.Lift
open Finset Ten

def threeDigit (i : ZMod 3) : ℤ := if i=0 then 0 else if i=1 then 1 else -1
def bad3 (i j : ZMod 3) : Prop := i=j ∧ i ≠ 0

def three : Pattern (ZMod 3) where
  b := id
  d := 0
  F := threeDigit
  C := threeDigit
  D := threeDigit
  forbidden := bad3
  W := fun i j k =>
    (if k=i+j ∧ i ≠ j then 3 else 0) + (if k=j then 2 else 0)
  mass := 12

def bad4 (i j : ZMod 4) : Prop := (i=1 ∧ j=0) ∨ (i=3 ∧ j=3)
def b4 (i : ZMod 4) := if i=0 then 2 else i
def fourDigit (i : ZMod 4) : ℤ := if i=1 then -1 else if i=3 then 1 else 0
def matrix4 (i j : ZMod 4) : ℕ :=
  if i=1 then (if j=0 then 0 else if j=2 then 8 else 10)
  else if i=3 then (if j=3 then 0 else if j=1 then 8 else 10)
  else (if j=0 ∨ j=3 then 9 else 5)

def four : Pattern (ZMod 4) where
  b := b4
  d := 2
  F := fourDigit
  C := fun i => (i.val : ℤ)
  D := fun k => ((k-2).val : ℤ)
  forbidden := bad4
  W := fun i j k =>
    (if k=b4 i+j then matrix4 i j else 0) + (if k=2+j then 7 else 0)
  mass := 56

theorem valid3 : three.Valid := by
  constructor <;> simp only [three,bad3] <;> decide +kernel

theorem valid4 : four.Valid := by
  constructor <;> simp only [four,bad4] <;> decide +kernel

end Primrose.SignedPart.Lift
