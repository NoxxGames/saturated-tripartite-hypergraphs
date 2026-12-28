module

public import Weighted

@[expose] public section

/-! Uniform, unweighted bounds for the damaged neutral incidence error.
The positive box and symmetric box share a single application of Slack.axis. -/
namespace Primrose.Sharp.Quant
open Finset Balance Slack SignedPart

def Interval (η : ℕ) (t c x : ℚ) : Prop :=
  -t - 3*(η:ℚ)*c ≤ x ∧ x ≤ 3*(η:ℚ)*(t+c)

theorem interval_of_cost {η m d : ℕ} {t c x : ℚ}
    (ht : 0 ≤ t) (hc : 0 ≤ c) (hmd : m+d ≤ η) (hd : d ≤ 1)
    (h : Cost t c 1 1 1 1 1 1 m d x) : Interval η t c x := by
  have hm : (m:ℚ)+d ≤ η := by exact_mod_cast hmd
  have hd' : (d:ℚ) ≤ 1 := by exact_mod_cast hd
  have hd0 : (0:ℚ) ≤ d := Nat.cast_nonneg _
  have up : (m:ℚ)*(1+1)+(m+d:ℚ)*1 ≤ 3*(η:ℚ) := by linarith
  have rad : (m:ℚ)*(1+1)+(m+d:ℚ)*1+d ≤ 3*(η:ℚ) := by linarith
  have a := mul_le_mul_of_nonneg_right hd' ht
  have b := mul_le_mul_of_nonneg_right up ht
  have f := mul_le_mul_of_nonneg_right rad hc
  unfold Cost at h
  dsimp only at h
  constructor <;> linarith only [a, b, f, h.1, h.2]

private theorem outside_interval {η : ℕ} {t c : ℚ}
    (ht : 0 ≤ t) (hc : 0 ≤ c) (x : ℚ) : Interval η t c (x-x) := by
  rw [sub_self]
  have h : 0 ≤ 3*(η:ℚ)*c := by positivity
  exact ⟨by linarith, by positivity⟩

variable {I V : Type} [DecidableEq I] [DecidableEq V]

def ErrorBound (H : I → V → V → Prop) (X : Finset I) (Y Z : Finset V) (n η : ℕ) : Prop :=
  ∀ (p : vec I V) (t c : ℚ), 0 ≤ t → 0 ≤ c →
    (∀ x, Box t c 1 1 (p x)) → ∀ x, Interval η t c (n * p x - op H X Y Z n p x)

variable [Fintype I] [Fintype V] [AddCommGroup V] {a : I → V}
  {R : I → V → V → Prop} {X E : Finset I} {Y Z : Finset V} {n r u : ℕ}

/-- Each axis has at most r+u+1 missing or exceptional positions combined.
At most one exceptional position contributes a negative summand. -/
theorem error_bound (hx : X.card = n) (hy : Y.card = n) (hz : Z.card = n)
    (hm : Fintype.card V = n+r) (hE : E.card ≤ 1)
    (inj : ∀ i ∉ E, ∀ j ∉ E, a i = a j → i = j) (hu : Damage.budget R u) :
    ErrorBound (live a R) X Y Z n (r+u+1) := by
  classical
  intro p t c ht hc box x
  have bx (i) := box (row i)
  have by' (j) := box (col j)
  have bz (k) := box (symb k)
  change Interval _ _ _ ((n:ℚ)*p x - applyOp (live a R) X Y Z n p x)
  have rearrange (a b c d : ℚ) : a - (b - c - d) = a + c + d - b := by ring
  rcases x with i | j | k
  · rw [applyOp]
    by_cases hi : i ∈ X
    case neg =>
      rw [ite_eq_right hi]
      exact outside_interval ht hc _
    rw [ite_eq_left hi, rearrange]
    have bad : Most u (fun j => ¬R i j (a i+j)) := on_row hu i _
    obtain ⟨m,d,hmd,_,hd,_,cost⟩ :=
      axis Y ∅ Z (fun j => a i + j) (R i) (u := u) hy hz hm
        (fun _ _ _ _ e => add_left_cancel e)
        (bad.count _ (fun j hj h => h (mem_filter.mp hj).2))
        _ _ _ (bx i) by' bz (by simp)
    rw [card_empty] at hmd hd
    simp only [margin, row, pay_live]
    exact interval_of_cost ht hc (by omega : m+d ≤ r+u+1) (by omega : d ≤ 1) cost
  · rw [applyOp]
    by_cases hj : j ∈ Y
    case neg =>
      rw [ite_eq_right hj]
      exact outside_interval ht hc _
    rw [ite_eq_left hj, rearrange]
    have bad : Most u (fun i => ¬R i j (a i+j)) :=
      Most.project (hu.2.1 j) Prod.fst (fun i => (i,a i+j)) (fun _ => rfl)
    obtain ⟨m,d,hmd,_,hd,_,cost⟩ :=
      axis X E Z (fun i => a i + j) (fun i k => R i j k) (u := u) hx hz hm
        (fun i hi i' hi' h => inj i hi i' hi' (add_right_cancel h))
        (bad.count _ (fun i hi h => h (mem_filter.mp hi).2))
        _ _ _ (by' j) bx bz (fun _ _ _ _ _ => bz _)
    have sw : (∑ i ∈ X, ∑ k ∈ Z, if k=a i+j ∧ ¬R i j k then
        p (col j)+p (row i)+p (symb k) else 0) = margin X Y Z (pay (live a R) p) (col j) := by
      simp only [margin, col, pay_live]
      apply sum_congr rfl
      intro i _
      rw [add_comm (p _) (p (row i))]
    rw [sw] at cost
    exact interval_of_cost ht hc (by omega : m+d ≤ r+u+1) (hd.trans hE) cost
  · rw [applyOp]
    by_cases hk : k ∈ Z
    case neg =>
      rw [ite_eq_right hk]
      exact outside_interval ht hc _
    rw [ite_eq_left hk, rearrange]
    have bad : Most u (fun i => ¬R i (k-a i) k) :=
      Most.project (hu.2.2 k) Prod.fst (fun i => (i,k-a i)) (fun _ => rfl)
    obtain ⟨m,d,hmd,_,hd,_,cost⟩ :=
      axis X E Y (fun i => k - a i) (fun i j => R i j k) (u := u) hx hy hm
        (fun i hi i' hi' h => inj i hi i' hi' (sub_right_inj.mp h))
        (bad.count _ (fun i hi h => h (mem_filter.mp hi).2))
        _ _ _ (bz k) bx by' (fun _ _ _ _ _ => by' _)
    have sw : (∑ i ∈ X, ∑ j ∈ Y, if j=k-a i ∧ ¬R i j k then
        p (symb k)+p (row i)+p (col j) else 0) = margin X Y Z (pay (live a R) p) (symb k) := by
      simp only [margin, symb, pay_live]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      have he : (j = k-a i) ↔ k = a i+j := by rw [eq_sub_iff_add_eq', eq_comm]
      simp only [he]
      split
      · ac_rfl
      · rfl
    rw [sw] at cost
    exact interval_of_cost ht hc (by omega : m+d ≤ r+u+1) (hd.trans hE) cost

end Primrose.Sharp.Quant
