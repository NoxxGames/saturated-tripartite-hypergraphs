module

public import QuantDegree

@[expose] public section

/-! Simultaneous unit weights on disjoint neutral and extra supports.
The correction demand is nonnegative, so its cost improves on the signed bound. -/
namespace Primrose.Sharp.Quant
open Finset Balance Slack

variable {I V : Type} {H K : I → V → V → Prop} {X : Finset I} {Y Z : Finset V}
  {n η : ℕ} {l v p q : vec I V}

/-- The change is controlled on the same neutral edge in the two tables. -/
structure Pair [Fintype I] [Fintype V] (H K : I → V → V → Prop)
    (X : Finset I) (Y Z : Finset V) (n η : ℕ) (base full : Table I V) : Prop where
  neutralUnit : Unit X Y Z base
  fullUnit : Unit X Y Z full
  neutral : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, H i j k →
    direct n η ≤ base i j k ∧ |full i j k - base i j k| ≤ 3 * lambdaSharp n η / 10
  offNeutral : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, ¬ H i j k → base i j k = 0
  extra : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, K i j k →
    full i j k = epsilonSharp n η (maxDegree X Y Z K)
  offFull : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, ¬ H i j k → ¬ K i j k → full i j k = 0
  unchanged : maxDegree X Y Z K = 0 → full = base

variable [Fintype I] [Fintype V] {base full : Table I V}

theorem Pair.improved (w : Pair H K X Y Z n η base full) (hη : 1 ≤ η) (hn : 8*η < n)
    {i j k} (hi : i ∈ X) (hj : j ∈ Y) (hk : k ∈ Z) (h : H i j k) :
    lambdaSharp n η < base i j k ∧ 7*lambdaSharp n η / 10 < full i j k := by
  obtain ⟨b, d⟩ := w.neutral i hi j hj k hk h
  have hb := (lambda_lt_direct hη hn).trans_le b
  exact ⟨hb, by linarith only [hb, (abs_le.mp d).1]⟩

theorem Pair.paper (w : Pair H K X Y Z n η base full) (hη : 1 ≤ η) (hn : 8*η < n)
    {i j k} (hi : i ∈ X) (hj : j ∈ Y) (hk : k ∈ Z) (h : H i j k) :
    lambdaSharp n η ≤ base i j k ∧
    |full i j k - base i j k| ≤ lambdaSharp n η/2 ∧
    lambdaSharp n η/2 ≤ full i j k := by
  obtain ⟨b, f⟩ := w.improved hη hn hi hj hk h
  have d := (w.neutral i hi j hj k hk h).2
  exact ⟨b.le, by linarith only [d, lambda_pos hn], by linarith only [f, lambda_pos hn]⟩

theorem Pair.extra_pos (w : Pair H K X Y Z n η base full) (hn : 8*η < n)
    {i j k} (hi : i ∈ X) (hj : j ∈ Y) (hk : k ∈ Z) (h : K i j k) :
    0 < full i j k := by
  rw [w.extra i hi j hj k hk h]
  exact epsilon_pos hn (degree_pos hi hj hk h)

variable [DecidableEq I] [DecidableEq V] [Nonempty V]

/-- No balance is needed for this auxiliary solve. For balanced demands
the common-margin argument restores the two other parts. -/
theorem Response.solve_bound (one : Response H X Y Z n p (fun _ => 1))
    (ctrl : Control H X Y Z n l v) (err : ErrorBound H X Y Z n η)
    (hy : Y.card = n) (hz : Z.card = n) (hn : 8*η < n)
    (t : vec I V) {A B : ℚ} (hab : A ≤ B) (ht : ∀ x, -A ≤ t x ∧ t x ≤ B) :
    ∃ q, Response H X Y Z n q t ∧ ∀ x, |q x| ≤ (3*B+2*A)/(3*gap n η) := by
  obtain ⟨s,hs⟩ := ctrl.solve t
  have h := adjust one hs
  exact ⟨_, h, h.bound err hy hz hn hab ht⟩

theorem Response.signed_bound (one : Response H X Y Z n p (fun _ => 1))
    (ctrl : Control H X Y Z n l v) (err : ErrorBound H X Y Z n η)
    (hy : Y.card = n) (hz : Z.card = n) (hn : 8*η < n)
    (t : vec I V) {B : ℚ} (ht : ∀ x, |t x| ≤ B) :
    ∃ q, Response H X Y Z n q t ∧ ∀ x, |q x| ≤ 5*B/(3*gap n η) := by
  have h := one.solve_bound ctrl err hy hz hn t (A := B) le_rfl (fun x => abs_le.mp (ht x))
  rwa [show 3*B + 2*B = 5*B by ring] at h

theorem Response.correction (one : Response H X Y Z n p (fun _ => 1))
    (ctrl : Control H X Y Z n l v) (err : ErrorBound H X Y Z n η)
    (hy : Y.card = n) (hz : Z.card = n) (hn : 8*η < n)
    (K : I → V → V → Prop) (ε : ℚ) (he : 0 ≤ ε) :
    ∃ q, Response H X Y Z n q (margin X Y Z (distribute X Y Z K ε)) ∧
      ∀ x, |q x| ≤ (maxDegree X Y Z K : ℚ)*ε/gap n η := by
  let B := (maxDegree X Y Z K : ℚ)*ε
  have hb : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) he
  have h := one.solve_bound ctrl err hy hz hn (margin X Y Z (distribute X Y Z K ε))
    hb (fun x => by rw [neg_zero]; exact demand_range X Y Z K he x)
  have eq : (3*B + 2*0)/(3*gap n η) = B/gap n η := by
    rw [mul_zero, add_zero, mul_div_mul_left _ _ (by norm_num : (3:ℚ) ≠ 0)]
  rwa [eq] at h

omit [DecidableEq I] [DecidableEq V] [Nonempty V] [Fintype I] [Fintype V] in
private theorem pay_change {b : ℚ} (h : ∀ x, |q x| ≤ b) {i j k} (he : H i j k) :
    |pay H (p-q) i j k - pay H p i j k| ≤ 3*b := by
  simp only [pay, ite_eq_left he, Pi.sub_apply]
  obtain ⟨r₁, r₂⟩ := abs_le.mp (h (row i))
  obtain ⟨c₁, c₂⟩ := abs_le.mp (h (col j))
  obtain ⟨s₁, s₂⟩ := abs_le.mp (h (symb k))
  apply abs_le.mpr
  constructor <;> linarith only [r₁,r₂,c₁,c₂,s₁,s₂]

theorem weights (ctrl : Control H X Y Z n l v) (err : ErrorBound H X Y Z n η)
    (hx : X.card = n) (hy : Y.card = n) (hz : Z.card = n) (hη : 1 ≤ η) (hn : 8*η < n)
    (disj : ∀ i j k, H i j k → ¬K i j k) :
    ∃ p full, Response H X Y Z n p (fun _ => 1) ∧ Pair H K X Y Z n η (pay H p) full := by
  obtain ⟨p, one, hp⟩ := neutral_response ctrl err hy hz hη hn
  let ℓ := maxDegree X Y Z K
  let ε := epsilonSharp n η ℓ
  let D := distribute X Y Z K ε
  have he : 0 ≤ ε := by
    rcases Nat.eq_zero_or_pos ℓ with e | e
    · simp [ε, e, epsilon_zero]
    · exact (epsilon_pos hn e).le
  obtain ⟨q, repair, hq⟩ := one.correction ctrl err hy hz hn K ε he
  have small : (ℓ:ℚ)*ε/gap n η ≤ lambdaSharp n η/10 := by
    rcases Nat.eq_zero_or_pos ℓ with e | e
    · rw [e, Nat.cast_zero, zero_mul, zero_div]
      exact div_nonneg (lambda_pos hn).le (by norm_num)
    · exact (epsilon_cost hn e).le
  have npos : 0 < n := by omega
  refine ⟨p, pay H (p-q) + D, one, one.unit hx hy hz npos,
    one.correct hx hy hz npos D repair, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _ j _ k _ h
    have hd : D i j k = 0 := by simp [D, distribute, onBox, disj i j k h]
    constructor
    · rw [pay, ite_eq_left h]
      linarith only [hp (row i), hp (col j), hp (symb k)]
    simp only [Pi.add_apply, hd, add_zero]
    apply (pay_change hq h).trans
    change 3*((ℓ:ℚ)*ε/gap n η) ≤ _
    linarith only [small]
  · intro i _ j _ k _ h
    simp [pay, h]
  · intro i hi j hj k hk he'
    have hh : ¬H i j k := fun h => disj i j k h he'
    simp [pay, hh, D, distribute, onBox, hi, hj, hk, he', ε, ℓ]
  · intro i _ j _ k _ hh he'
    simp [pay, hh, D, distribute, onBox, he']
  · intro eq
    have qe : q = 0 := by
      funext x
      have h := hq x
      rw [eq, Nat.cast_zero, zero_mul, zero_div] at h
      exact abs_nonpos_iff.mp h
    have de : D = 0 := by
      funext i j k
      simp [D, ε, ℓ, eq, epsilon_zero, distribute]
    rw [qe, de, sub_zero, add_zero]

end Primrose.Sharp.Quant
