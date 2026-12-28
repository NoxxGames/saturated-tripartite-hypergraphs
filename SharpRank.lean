module

public import RealSpan
public import SharpFour

@[expose] public section

/-! Testing the actual, zero-extended neutral span with integer coefficients.
A single balanced triple outside the kernel certifies failure of realRank. -/
namespace Primrose.Sharp
open Finset Balance Slack Ten

section Obstruction
variable {V : Type} [DecidableEq V] [Fintype V]
  {X Y Z : Finset V} {H : V → V → V → Prop}

/-- Linear extension of assigned images of coordinate vectors. -/
noncomputable def extend {D M : Type} [Fintype D] [AddCommGroup M] [Module ℝ M]
    (b : D → M) : (D → ℝ) →ₗ[ℝ] M where
  toFun v := ∑ x, v x • b x
  map_add' v w := by simp [add_smul, sum_add_distrib]
  map_smul' c v := by simp [mul_smul, smul_sum]

theorem extend_single {D M : Type} [Fintype D] [DecidableEq D] [AddCommGroup M] [Module ℝ M]
    (b : D → M) (x : D) : extend b (Pi.single x 1) = b x := by
  change (∑ t, (Pi.single x (1 : ℝ) : D → ℝ) t • b t) = b x
  simp [Pi.single_apply, ite_smul]

theorem outside_span (p q s : V → ℤ)
    (rel : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, H i j k → p i + q j + s k = 0)
    {a b c : V} (ha : a ∈ X) (hb : b ∈ Y) (hc : c ∈ Z)
    (ne : p a + q b + s c ≠ 0) : ¬ RealSpan H X Y Z := by
  intro span
  let val : Nodes V V → ℝ := Sum.elim (fun i => (p i : ℝ))
    (Sum.elim (fun j => (q j : ℝ)) (fun k => (s k : ℝ)))
  let L := extend val
  have eval (i j k : V) : L (edgeVector i j k) = ((p i + q j + s k : ℤ) : ℝ) := by
    simp only [L, edgeVector, unitV, map_add, extend_single, Int.cast_add]
    rfl
  have le : Submodule.span ℝ {e | ∃ i ∈ X, ∃ j ∈ Y, ∃ k ∈ Z, H i j k ∧ e = edgeVector i j k}
      ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, j, hj, k, hk, h, rfl⟩
    change L (edgeVector i j k) = 0
    rw [eval, rel i hi j hj k hk h, Int.cast_zero]
  have mem := span (fun i => if i = a then 1 else 0)
    (fun j => if j = b then 1 else 0) (fun k => if k = c then 1 else 0)
    (by simp [ha, hb]) (by simp [ha, hc])
  have eq : L (edgeVector a b c) = 0 := by
    simpa [ite_smul, ha, hb, hc, edgeVector] using LinearMap.mem_ker.mp (le mem)
  rw [eval, Int.cast_eq_zero] at eq
  exact ne eq
end Obstruction

namespace Two
abbrev V := ZMod 2
def base (_ : V) : V := 0
def neutral (_ : V) : Finset V := {0}

theorem rank (y z : V → V) : ¬ realRank base ∅ y z Damage.empty := by
  simp only [realRank, image_empty, sdiff_empty]
  apply outside_span (fun _ => 0) (fun j => if j = 1 then 1 else 0)
    (fun k => if k = 1 then -1 else 0) _ (mem_univ 0) (mem_univ 1) (mem_univ 0) (by decide)
  intro i _ j _ k _ he
  have h : k = j := by simpa [Slack.live, base, Damage.empty] using he
  rw [h]
  split <;> decide

theorem counterexample (y z : V → V) :
    Fintype.card V = 2 ∧
    (∀ i, i ≠ 1 → base i = (Equiv.refl V) i) ∧
    legal base neutral ∅ y z ∧ ¬ realRank base ∅ y z Damage.empty := by
  refine ⟨ZMod.card 2, ?_, by simp [legal], rank y z⟩
  decide
end Two

namespace Five
abbrev V := ZMod 5
def base (i : V) : V := if i = 0 then 1 else i
def offsets (i : V) : Finset V := if i = 2 then {0, 4} else {0}
def pin : Finset V := {2}
def y (_ : V) : V := 0
def z (_ : V) : V := 1

-- The removed entries are set to zero in all three arrays.
def p (i : V) : ℤ := if i = 0 ∨ i = 1 then -2 else if i = 3 then -1 else if i = 4 then -3 else 0
def q (j : V) : ℤ := if j = 1 then 1 else if j = 2 then -1 else if j = 3 then 2 else 0
def s (k : V) : ℤ := if k = 0 then 2 else if k = 2 then 1 else if k = 3 then 3 else 0

theorem relation : ∀ i j k, i ≠ 2 → j ≠ 0 → k ≠ 1 →
    k = base i + j → p i + q j + s k = 0 := by decide

theorem rank : ¬ realRank base pin y z Damage.empty := by
  unfold realRank
  apply outside_span p q s _ (a := 0) (b := 1) (c := 0)
    (by decide) (by decide) (by decide) (by decide)
  intro i hi j hj k hk he
  simp only [pin, y, z, image_singleton, mem_sdiff, mem_univ, true_and, mem_singleton] at hi hj hk
  exact relation i j k hi hj hk he.1

theorem counterexample :
    Fintype.card V = 5 ∧ pin.card = 1 ∧
    (∀ i, i ≠ 0 → base i = (Equiv.refl V) i) ∧ (∀ i, 0 ∈ offsets i) ∧
    offset base 2 (y 2) (z 2) = 4 ∧ legal base offsets pin y z ∧
    ¬ realRank base pin y z Damage.empty := by
  exact ⟨ZMod.card 5, by decide, fun _ hi => ite_eq_right hi, by decide, by decide,
    by simp [legal, pin]; decide, rank⟩
end Five

namespace Four

theorem rank (y z : V → V) : ¬ realRank base ∅ y z cut := by
  simp only [realRank, image_empty, sdiff_empty]
  apply outside_span f g (fun k => -h k) _ (mem_univ 1) (mem_univ 0) (mem_univ 2) (by decide)
  intro i _ j _ k _ he
  have hm : Four.live i j k :=
    ⟨by simp [member, neutral, offset, he.1], he.2⟩
  rw [relation i j k hm, add_neg_cancel]
end Four
end Primrose.Sharp
