module

public import Estimates
public import Board
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Rational neutral correction without a spectral argument or limits.
  We only need n ≥ 3(r+1)+1, which holds throughout the binary constructions.
  All maps have the full vertex types. On deleted coordinates the operator
  is just multiplication by n. -/
namespace Primrose.Balance
open Finset

abbrev Nodes (I V : Type) := I ⊕ V ⊕ V
abbrev vec (I V : Type) := Nodes I V → ℚ
abbrev Table (I V : Type) := I → V → V → ℚ

variable {I V : Type}
def row (i : I) : Nodes I V := .inl i
def col (j : V) : Nodes I V := .inr (.inl j)
def symb (k : V) : Nodes I V := .inr (.inr k)

-- For a table we use the actual three coordinate sums on the surviving box.
def margin (X : Finset I) (Y Z : Finset V) (w : Table I V) : vec I V
  | .inl i => ∑ j ∈ Y, ∑ k ∈ Z, w i j k
  | .inr (.inl j) => ∑ i ∈ X, ∑ k ∈ Z, w i j k
  | .inr (.inr k) => ∑ i ∈ X, ∑ j ∈ Y, w i j k

variable [DecidableEq I] [AddCommGroup V] [DecidableEq V]

def neutral (a : I → V) (p : vec I V) : Table I V :=
  fun i j k => if k = a i + j then p (row i) + p (col j) + p (symb k) else 0

def act (a : I → V) (X : Finset I) (Y Z : Finset V) (n : ℕ)
    (p : vec I V) : vec I V
  | .inl i => if i ∈ X then margin X Y Z (neutral a p) (row i) -
      (∑ j ∈ Y, p (col j)) - ∑ k ∈ Z, p (symb k) else n * p (row i)
  | .inr (.inl j) => if j ∈ Y then margin X Y Z (neutral a p) (col j) -
      (∑ i ∈ X, p (row i)) - ∑ k ∈ Z, p (symb k) else n * p (col j)
  | .inr (.inr k) => if k ∈ Z then margin X Y Z (neutral a p) (symb k) -
      (∑ i ∈ X, p (row i)) - ∑ j ∈ Y, p (col j) else n * p (symb k)

section linear
variable (a : I → V) (X : Finset I) (Y Z : Finset V) (n : ℕ)

omit [DecidableEq I] [AddCommGroup V] [DecidableEq V] in
theorem margin_add (u v : Table I V) (i : Nodes I V) :
    margin X Y Z (u+v) i = margin X Y Z u i + margin X Y Z v i := by
  rcases i with i|j|k <;> simp [margin,sum_add_distrib]

omit [DecidableEq I] [AddCommGroup V] [DecidableEq V] in
theorem margin_sub (u v : Table I V) (i : Nodes I V) :
    margin X Y Z (u-v) i = margin X Y Z u i - margin X Y Z v i := by
  rcases i with i|j|k <;> simp [margin,sum_sub_distrib]

omit [DecidableEq I] [AddCommGroup V] [DecidableEq V] in
theorem margin_smul (t : ℚ) (u : Table I V) (i : Nodes I V) :
    margin X Y Z (t • u) i = t * margin X Y Z u i := by
  rcases i with i|j|k <;> simp [margin,mul_sum]

omit [DecidableEq I] in
theorem neutral_add (p q : vec I V) :
    neutral a (p+q) = neutral a p + neutral a q := by
  funext i j k
  simp only [neutral,Pi.add_apply]
  split <;> abel

omit [DecidableEq I] in
theorem neutral_smul (t : ℚ) (p : vec I V) :
    neutral a (t • p) = t • neutral a p := by
  funext i j k
  simp [neutral,mul_add]

def operator : vec I V →ₗ[ℚ] vec I V where
  toFun := act a X Y Z n
  map_add' p q := by
    funext u
    rcases u with i|j|k <;>
      simp only [act,Pi.add_apply,neutral_add,margin_add,sum_add_distrib,mul_add] <;>
      split <;> abel
  map_smul' t p := by
    funext u
    rcases u with i|j|k <;>
      simp only [act,Pi.smul_apply,smul_eq_mul,neutral_smul,margin_smul,
        RingHom.id_apply,← mul_sum] <;> split <;> ring

end linear

variable {a : I → V} {X : Finset I} {Y Z : Finset V} {n r : ℕ}

/-- This formulation uses a single enlarged unit box. When the potential
    lies in it, the equation controls the image discrepancy at every vertex. -/
theorem error_box (est : Estimates a X Y Z n r) (p : vec I V) (c : ℚ)
    (hc : 0 ≤ c) (hp : ∀ u, -c ≤ p u ∧ p u ≤ 1+c) (u : Nodes I V) :
    -1 - 3*((r:ℚ)+1)*c ≤ (n:ℚ)*p u - operator a X Y Z n p u ∧
      (n:ℚ)*p u - operator a X Y Z n p u ≤ 3*((r:ℚ)+1)*(1+c) := by
  have facts := est (fun i => p (row i)) (fun j => p (col j)) (fun k => p (symb k))
    c hc (fun _ => hp _) (fun _ => hp _) (fun _ => hp _)
  have hn : -1 - 3*((r:ℚ)+1)*c ≤ 0 := by
    have h : 0 ≤ 3*((r:ℚ)+1)*c := by positivity
    linarith
  have h₀ : (0:ℚ) ≤ 3*((r:ℚ)+1)*(1+c) := by positivity
  change _ ≤ _ - act a X Y Z n p u ∧ _ - act a X Y Z n p u ≤ _
  rcases u with i|j|k
  · rw [act]
    by_cases h : i ∈ X
    · rw [ite_eq_left h]
      have ht := facts.1 i h
      change -1 - _ ≤ _ * p (row i) - _ ∧ _ * p (row i) - _ ≤ _
      simp only [margin,neutral,row,col,symb] at ht ⊢
      constructor <;> linarith only [ht.1,ht.2]
    · simp only [ite_eq_right h,row,sub_self];exact ⟨hn,h₀⟩
  · rw [act]
    by_cases h : j ∈ Y
    · rw [ite_eq_left h]
      have ht := facts.2.1 j h
      simp only [margin,neutral,row,col,symb] at ht ⊢
      constructor <;> linarith only [ht.1,ht.2]
    · simp only [ite_eq_right h,col,sub_self];exact ⟨hn,h₀⟩
  · rw [act]
    by_cases h : k ∈ Z
    · rw [ite_eq_left h]
      have ht := facts.2.2 k h
      simp only [margin,neutral,row,col,symb] at ht ⊢
      constructor <;> linarith only [ht.1,ht.2]
    · simp only [ite_eq_right h,symb,sub_self];exact ⟨hn,h₀⟩


/-- Two bounds suffice. A solution of the homogeneous equation is bounded
    in a fixed box independent of its scale. The solution for unit input
    lies in the unit box itself. -/
theorem maximum_principle {J : Type} [Fintype J] [Nonempty J]
    {b n t : ℚ} (_hb : 0 ≤ b) (hn : b+1 ≤ n) (_ht : 0 ≤ t) (ht' : t ≤ 1)
    (p : J → ℚ)
    (bound : ∀ c : ℚ, 0 ≤ c → (∀ i, -c ≤ p i ∧ p i ≤ 1+c) →
       ∀ i, -1 - b*c ≤ n*p i - t ∧ n*p i - t ≤ b*(1+c)) :
    ∀ i, t-1 ≤ p i ∧ p i ≤ 1 + (1-t) := by
  classical
  let score (i : J) := max (-p i) (p i - 1)
  obtain ⟨v,_,hv⟩ := exists_max_image univ score univ_nonempty
  let c := score v
  have both : ∀ i, -c ≤ p i ∧ p i ≤ 1+c := by
    intro i
    have h := hv i (mem_univ i)
    change max _ _ ≤ c at h
    obtain ⟨h1,h2⟩ := max_le_iff.mp h
    constructor <;> linarith only [h1,h2]
  have upper : c ≤ 1-t := by
    by_contra! hi
    have hc : 0 ≤ c := by linarith
    obtain ⟨hu,hl⟩ := bound c hc both v
    have mul := mul_le_mul_of_nonneg_right hn hc
    have mul' := mul_le_mul_of_nonneg_right hn (show 0 ≤ 1+c by linarith)
    have e : c = -p v ∨ c = p v-1 := max_choice _ _
    rcases e with e|e
    · rw [show p v = -c by linarith only [e]] at hu
      linarith
    · rw [show p v = 1+c by linarith only [e]] at hl
      linarith
  intro i
  obtain ⟨h1,h2⟩ := both i
  constructor <;> linarith only [upper,h1,h2]

variable [Fintype I] [Fintype V]

theorem box_of_const (est : Estimates a X Y Z n r) (hn : 3*(r+1)<n)
    {t : ℚ} (ht : 0 ≤ t) (ht' : t ≤ 1) {p : vec I V}
    (sol : operator a X Y Z n p = fun _ => t) :
    ∀ i, t-1 ≤ p i ∧ p i ≤ 1+(1-t) := by
  have : Nonempty (Nodes I V) := ⟨col 0⟩
  have hs : 3*((r:ℚ)+1)+1 ≤ (n:ℚ) := by exact_mod_cast hn
  apply maximum_principle (by positivity) hs ht ht' p
  intro c hc bp i
  have h := error_box est p c hc bp i
  rw [sol] at h
  exact h

theorem solve (est : Estimates a X Y Z n r) (hn : 3*(r+1)<n) :
    Function.Surjective (operator a X Y Z n) := by
  apply LinearMap.surjective_of_injective
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  funext i
  change p i = 0
  by_contra h
  let c : ℚ := 3 / p i
  have ht : operator a X Y Z n (c • p) = fun _ => 0 := by rw [map_smul,hp,smul_zero];rfl
  have hu := (box_of_const est hn (by norm_num) (by norm_num) ht i).2
  change (3 / p i) * p i ≤ (1:ℚ) + (1 - 0) at hu
  rw [div_mul_cancel₀ _ h] at hu
  norm_num at hu

/-- For the all-one right side, strict positivity at rows implies positive
    neutral edge weights, even if some columns attain the lower endpoint. -/
theorem positive_row (est : Estimates a X Y Z n r) (hn : 3*(r+1)<n)
    {p : vec I V} (sol : operator a X Y Z n p = fun _ => 1) :
    (∀ u, 0 ≤ p u) ∧ ∀ i ∈ X, 0 < p (row i) := by
  have box := box_of_const est hn (by norm_num) (by norm_num) sol
  simp only [sub_self, add_zero] at box
  refine ⟨fun u => (box u).1,?_⟩
  intro i hi
  have B := (est (fun i => p (row i)) (fun j => p (col j)) (fun k => p (symb k))
    0 le_rfl (by simpa using fun i => box (row i))
    (by simpa using fun j => box (col j)) (by simpa using fun k => box (symb k))).1 i hi
  have h := congrFun sol (row i)
  change act _ _ _ _ _ _ (row i) = 1 at h
  simp only [act,row,ite_eq_left hi,neutral,margin,col,symb] at h B
  have low : 1 ≤ (n:ℚ)*p (row i) := by
    unfold row
    linarith only [B.1,h]
  by_contra! hn'
  have z := mul_nonpos_of_nonneg_of_nonpos (show (0:ℚ) ≤ n by positivity) hn'
  linarith
end Primrose.Balance
