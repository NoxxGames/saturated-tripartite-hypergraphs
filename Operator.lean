module

public import Rates

@[expose] public section

namespace Primrose.Slack
open Finset Balance
variable {I V : Type}
open Classical in
noncomputable def pay (H : I → V → V → Prop) (p : vec I V) : Table I V :=
  fun i j k => if H i j k then p (row i) + p (col j) + p (symb k) else 0

variable [DecidableEq I] [DecidableEq V]
noncomputable def applyOp (H : I → V → V → Prop) (X : Finset I) (Y Z : Finset V) (n : ℕ)
    (p : vec I V) : vec I V
  | .inl i => if i ∈ X then margin X Y Z (pay H p) (row i) -
      (∑ j ∈ Y, p (col j)) - ∑ k ∈ Z, p (symb k) else n * p (row i)
  | .inr (.inl j) => if j ∈ Y then margin X Y Z (pay H p) (col j) -
      (∑ i ∈ X, p (row i)) - ∑ k ∈ Z, p (symb k) else n * p (col j)
  | .inr (.inr k) => if k ∈ Z then margin X Y Z (pay H p) (symb k) -
      (∑ i ∈ X, p (row i)) - ∑ j ∈ Y, p (col j) else n * p (symb k)

section
variable (H : I → V → V → Prop) (X : Finset I) (Y Z : Finset V) (n : ℕ)

omit [DecidableEq I] [DecidableEq V] in
theorem pay_add (p q : vec I V) : pay H (p+q) = pay H p + pay H q := by
  classical
  funext i j k
  simp only [pay,Pi.add_apply]
  split <;> abel

omit [DecidableEq I] [DecidableEq V] in
theorem pay_smul (t : ℚ) (p : vec I V) : pay H (t • p) = t • pay H p := by
  classical
  funext i j k
  simp [pay,mul_add]

noncomputable def op : vec I V →ₗ[ℚ] vec I V where
  toFun := applyOp H X Y Z n
  map_add' p q := by
    funext u
    rcases u with i|j|k <;>
      simp only [applyOp,Pi.add_apply,pay_add,margin_add,sum_add_distrib,mul_add] <;>
      split <;> abel
  map_smul' t p := by
    funext u
    rcases u with i|j|k <;>
      simp only [applyOp,Pi.smul_apply,smul_eq_mul,pay_smul,margin_smul,
        RingHom.id_apply,← mul_sum] <;> split <;> ring
end

/-- Sufficient conditions for invertibility and strict positivity on H. -/
structure Control (H : I → V → V → Prop) (X : Finset I) (Y Z : Finset V) (n : ℕ)
    (l v : vec I V) : Prop where
  vn : ∀ i, 0 < v i
  keep : ∀ (t c : ℚ), 0 ≤ t → 0 < c → ∀ p : vec I V,
    (∀ u, Box t c (l u) (v u) (p u)) →
    ∀ u, Safe n t c (l u) (v u) ((n:ℚ)*p u - op H X Y Z n p u)
  make : ∀ p : vec I V, (∀ u, Box 1 0 (l u) (v u) (p u)) →
    ∀ i ∈ X, -1 < (n:ℚ)*p (row i) - op H X Y Z n p (row i)

variable {H : I → V → V → Prop} {X : Finset I} {Y Z : Finset V} {n : ℕ} {l v : vec I V}
variable [Fintype I] [Fintype V] [Nonempty V]

theorem Control.solve (est : Control H X Y Z n l v) :
    Function.Surjective (op H X Y Z n) := by
  have : Nonempty (Nodes I V) := ⟨col (Classical.arbitrary V)⟩
  apply LinearMap.surjective_of_injective
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  have b := maximum (p := p) (cap := l) (n := n) (t := 0) est.vn (fun c hc hb u => by
    have f := est.keep 0 c le_rfl hc p hb u
    rw [hp] at f
    exact f)
  funext i
  change p i = 0
  have h := b i
  simp [Box] at h
  exact le_antisymm h.2 h.1

theorem Control.solution (est : Control H X Y Z n l v) {p : vec I V}
    (sol : op H X Y Z n p = fun _ => 1) :
    (∀ u, 0 ≤ p u) ∧ ∀ i ∈ X, 0 < p (row i) := by
  have : Nonempty (Nodes I V) := ⟨col (Classical.arbitrary V)⟩
  have b := maximum (p := p) (cap := l) (n := n) (t := 1) est.vn (fun c hc hb u => by
    have f := est.keep 1 c zero_le_one hc p hb u
    rw [sol] at f
    exact f)
  refine ⟨fun u => by simpa using (b u).1,?_⟩
  intro i hi
  have h := est.make p b i hi
  rw [sol] at h
  by_contra! hn
  linarith [mul_nonpos_of_nonneg_of_nonpos (show (0:ℚ) ≤ n by positivity) hn]

omit [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V] [Nonempty V] in
theorem outside {n : ℕ} (hn : 0 < n) {t c cap rate : ℚ} (ht : 0 ≤ t)
    (hc : 0<c) (hp : 1 ≤ cap) (hr : 0 < rate) (x : ℚ) :
    Safe n t c cap rate ((n:ℚ)*x - n*x) := by
  have nz := mul_pos (mul_pos (show 0 < (n:ℚ) by exact_mod_cast hn) hr) hc
  have m : 1 ≤ (n:ℚ) := by exact_mod_cast hn
  have p : 1 ≤ (n:ℚ)*cap := one_le_mul_of_one_le_of_one_le m hp
  intro _
  constructor <;> linarith [mul_le_mul_of_nonneg_right p ht]
end Primrose.Slack
