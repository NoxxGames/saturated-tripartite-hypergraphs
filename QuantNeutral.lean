module

public import QuantResponse

@[expose] public section

/-! The normalized neutral solution and the explicit constants in the
strong-density paragraph. All subtractions in the constants are rational. -/
namespace Primrose.Sharp.Quant
open Finset Balance Slack

def lambdaSharp (n η : ℕ) : ℚ := (1 - 3*(η:ℚ)/gap n η) / n
def epsilonSharp (n η ℓ : ℕ) : ℚ := lambdaSharp n η * gap n η / (10*ℓ)
def direct (n η : ℕ) : ℚ := (((n:ℚ)-3*η-1)/((n:ℚ)-η))/n
def ceilingP (n η : ℕ) : ℚ := 1 / ((n:ℚ)-3*η)

variable {n η ℓ : ℕ}

theorem cast_pos (hn : 8*η < n) : 0 < (n:ℚ) :=
  Nat.cast_pos.mpr (by omega)

theorem cast_dense (hn : 8*η < n) : 8*(η:ℚ) < n := by exact_mod_cast hn

theorem lambda_formula (hn : 8*η < n) :
    lambdaSharp n η = (((n:ℚ)-8*η)/gap n η)/n := by
  unfold lambdaSharp
  congr 1
  apply (eq_div_iff (gap_pos hn).ne').mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ (gap_pos hn).ne', gap]
  ring

theorem lambda_pos (hn : 8*η < n) : 0 < lambdaSharp n η := by
  rw [lambda_formula hn]
  exact div_pos (div_pos (sub_pos.mpr (cast_dense hn)) (gap_pos hn)) (cast_pos hn)

theorem epsilon_formula (hn : 8*η < n) :
    epsilonSharp n η ℓ = ((n:ℚ)-8*η)/(10*n*ℓ) := by
  rw [epsilonSharp, lambda_formula hn, div_right_comm, div_mul_cancel₀ _ (gap_pos hn).ne']
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem epsilon_pos (hn : 8*η < n) (hl : 0 < ℓ) : 0 < epsilonSharp n η ℓ :=
  div_pos (mul_pos (lambda_pos hn) (gap_pos hn)) (by positivity)

theorem epsilon_zero (n η : ℕ) : epsilonSharp n η 0 = 0 := by simp [epsilonSharp]

theorem epsilon_cost (hn : 8*η < n) (hl : 0 < ℓ) :
    ((ℓ:ℚ) * epsilonSharp n η ℓ) / gap n η = lambdaSharp n η / 10 := by
  have hg := gap_pos hn
  have hℓ : 0 < (ℓ:ℚ) := Nat.cast_pos.mpr hl
  unfold epsilonSharp
  field_simp

theorem direct_formula (hn : 8*η < n) :
    direct n η = 3*((n:ℚ)-3*η-1)/(n*(3*(n:ℚ)-3*η)) := by
  have h : 0 < (n:ℚ)-η := by linarith [cast_dense hn, Nat.cast_nonneg (α := ℚ) η]
  have hp := cast_pos hn
  have hd : 0 < 3*(n:ℚ)-3*η := by linarith
  unfold direct
  field_simp

/-- After cancelling the positive denominators, the excess numerator is
n(η-1) + 7η² + 5η. The extra one in η ensures strict improvement. -/
theorem lambda_lt_direct (hη : 1 ≤ η) (hn : 8*η < n) :
    lambdaSharp n η < direct n η := by
  have ha : 1 ≤ (η:ℚ) := by exact_mod_cast hη
  have hb : 0 < (n:ℚ)-η := by linarith [cast_dense hn]
  rw [lambda_formula hn, direct, div_lt_div_iff_of_pos_right (cast_pos hn),
    div_lt_div_iff₀ (gap_pos hn) hb]
  unfold gap
  have e := mul_le_mul_of_nonneg_left ha (cast_pos hn).le
  linarith only [ha, e, sq_nonneg (η:ℚ)]

theorem normalize_num (hn : 8*η < n) {s x : ℚ}
    (hp : 0 < 1+s) (hs : s ≤ 2*n*ceilingP n η)
    (hx : (1-ceilingP n η)/n ≤ x) (hη : 1 ≤ η) :
    direct n η / 3 ≤ (1+s)⁻¹ * x := by
  have ha : 1 ≤ (η:ℚ) := by exact_mod_cast hη
  have hb : 0 < (n:ℚ)-η := by linarith [cast_dense hn]
  have hc : 0 < (n:ℚ)-3*η := by linarith [cast_dense hn]
  have hpos := cast_pos hn
  have hd := (lambda_pos hn).trans (lambda_lt_direct hη hn)
  rw [inv_mul_eq_div, le_div_iff₀ hp]
  calc
    _ ≤ direct n η / 3 * (1 + 2*n*ceilingP n η) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs]) (by positivity)
    _ = (1-ceilingP n η)/n := by
      unfold direct ceilingP
      field_simp
      ring
    _ ≤ x := hx

variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V] [Nonempty V]
  {H : I → V → V → Prop} {X : Finset I} {Y Z : Finset V} {l v p : vec I V}

theorem potential (ctrl : Control H X Y Z n l v) (err : ErrorBound H X Y Z n η)
    (hn : 8*η < n) (sol : op H X Y Z n p = fun _ => 1) :
    ∀ x, (1-ceilingP n η)/n ≤ p x ∧ p x ≤ ceilingP n η := by
  have h0 := (ctrl.solution sol).1
  have : Nonempty (Nodes I V) := ⟨col (Classical.arbitrary V)⟩
  obtain ⟨y, _, best⟩ := exists_max_image univ p univ_nonempty
  have box (x) : Box (p y) 0 1 1 (p x) := by
    simpa [Box] using And.intro (h0 x) (best x (mem_univ _))
  have h (x) : -p y ≤ (n:ℚ)*p x - 1 ∧ (n:ℚ)*p x - 1 ≤ 3*η*p y := by
    have e := err p (p y) 0 (h0 y) le_rfl box x
    rw [sol] at e
    simpa only [Interval, mul_zero, sub_zero, add_zero] using e
  have hc : 0 < (n:ℚ)-3*η := by linarith [cast_dense hn, Nat.cast_nonneg (α := ℚ) η]
  have top : p y ≤ ceilingP n η := by
    apply (le_div_iff₀ hc).mpr
    linarith only [(h y).2]
  intro x
  exact ⟨(div_le_iff₀ (cast_pos hn)).mpr (by linarith only [(h x).1, top]),
    (best x (mem_univ x)).trans top⟩

theorem neutral_response (ctrl : Control H X Y Z n l v) (err : ErrorBound H X Y Z n η)
    (hy : Y.card = n) (hz : Z.card = n) (hη : 1 ≤ η) (hn : 8*η < n) :
    ∃ p : vec I V, Response H X Y Z n p (fun _ => 1) ∧ ∀ x, direct n η / 3 ≤ p x := by
  obtain ⟨q, hq⟩ := ctrl.solve (fun _ => 1)
  have h0 := (ctrl.solution hq).1
  have h := potential ctrl err hn hq
  have pos : 0 < 1 + mass Y Z q := by
    have h1 : 0 ≤ ∑ j ∈ Y, q (col j) := sum_nonneg (fun j _ => h0 _)
    have h2 : 0 ≤ ∑ k ∈ Z, q (symb k) := sum_nonneg (fun k _ => h0 _)
    unfold mass
    linarith only [h1,h2]
  have bound (s : Finset V) (hs : s.card=n) (f : V → Nodes I V) :
      (∑ j ∈ s, q (f j)) ≤ n*ceilingP n η := by
    calc
      _ ≤ ∑ _ ∈ s, ceilingP n η := sum_le_sum (fun j _ => (h _).2)
      _ = _ := by rw [sum_const, hs, nsmul_eq_mul]
  have upper : mass Y Z q ≤ 2*n*ceilingP n η := by
    unfold mass
    linarith only [bound Y hy col, bound Z hz symb]
  exact ⟨_, normalize hq pos, fun x => normalize_num hn pos upper (h x).1 hη⟩

end Primrose.Sharp.Quant
