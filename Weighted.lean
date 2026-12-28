module

public import Operator
public import SparseMask

@[expose] public section

/-! Pointwise bounds for all remaining physical vertices. A column or symbol
is at unit cap whenever the exceptional incidence exists there. Hence a
subtracted exceptional value can cost at most one in the fixed box. -/
namespace Primrose.Slack
open Finset Balance SignedPart
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V]
variable (X E : Finset I) (Y Z : Finset V) (a : I → V) (R : I → V → V → Prop)
  (r u : ℕ)
def live (i : I) (j k : V) : Prop := k = a i+j ∧ ¬ R i j k
def goodY (j : V) : Prop :=
  ∃ i ∈ E, i ∈ X ∧ a i + j ∈ Z ∧ ¬ R i j (a i+j)
def goodZ (k : V) : Prop :=
  ∃ i ∈ E, i ∈ X ∧ k - a i ∈ Y ∧ ¬ R i (k-a i) k

noncomputable def limit (b : ℚ) : vec I V
  | .inl _ => b
  | .inr (.inl j) => cap (r+u) r (goodY X E Z a R j)
  | .inr (.inr k) => cap (r+u) r (goodZ X E Y a R k)

variable {X E Y Z a R r u} {n : ℕ} {e : Bool}

omit [Fintype I] [Fintype V] [DecidableEq V] [DecidableEq I] in
lemma range {p : vec I V} {t c : ℚ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (box : ∀ x, Box t c (limit X E Y Z a R r u 1 x) (limit X E Y Z a R r u (beta (r+u)) x) (p x)) :
    (∀ i, Box t c 1 (beta (r+u)) (p (row i))) ∧
    (∀ j, Box t c (height (r+u) r) (height (r+u) r) (p (col j))) ∧
    (∀ k, Box t c (height (r+u) r) (height (r+u) r) (p (symb k))) := by
  refine ⟨fun i => box (row i), fun j => ?_,fun k => ?_⟩
  · have h := (cap_bounds (r+u) r (goodY X E Z a R j)).2
    exact expand ht hc h h (box (col j))
  · have h := (cap_bounds (r+u) r (goodZ X E Y a R k)).2
    exact expand ht hc h h (box (symb k))

open Classical in
omit [Fintype I] [Fintype V] [DecidableEq I] in
lemma pay_live (p : vec I V) (i : I) (j k : V) :
    pay (live a R) p i j k =
      if k = a i+j ∧ ¬ R i j k then p (row i) + p (col j) + p (symb k) else 0 := by
  by_cases h : k = a i+j ∧ ¬ R i j k <;> simp [pay,live,h]

omit [Fintype I] [DecidableEq I] in
lemma row_safe (hy : Y.card=n) (hz : Z.card=n) (hm : Fintype.card V=n+r)
    (hu : ∀ i, Most u (fun j => ¬R i j (a i+j))) (hn : Enough n (r+u) r e)
    {p : vec I V} {t c : ℚ}
    (ht : 0 ≤ t) (hc : 0 ≤ c)
    (box : ∀ x, Box t c (limit X E Y Z a R r u 1 x) (limit X E Y Z a R r u (beta (r+u)) x) (p x))
    (i : I) :
    let er := (n:ℚ)*p (row i) - (margin X Y Z (pay (live a R) p) (row i) -
      (∑ j ∈ Y, p (col j)) - ∑ k ∈ Z, p (symb k))
    Safe n t c 1 (beta (r+u)) er ∧ (c = 0 → 0 ≤ er) := by
  classical
  obtain ⟨bx,by',bz⟩ := range ht hc box
  obtain ⟨M,D,hMD,_,hD,_,cost⟩ := axis Y ∅ Z (fun j => a i+j) (R i) (u := u) hy hz hm
    (fun _ _ _ _ eq => add_left_cancel eq)
    ((hu i).count _ (fun j hj good => good (mem_filter.mp hj).2))
    _ _ _ (bx i) by' bz (by simp)
  rw [card_empty] at hD hMD
  have hd : D = 0 := by omega
  subst D
  have hh := row_safety hn ht (by omega : M ≤ r+u) cost
  simp only [margin,row,pay_live]
  rw [show ∀ a b c d : ℚ, a-(b-c-d) = a+c+d-b from fun _ _ _ _ => by ring]
  exact hh

set_option maxHeartbeats 800000 in
theorem controlled (hx : X.card=n) (hy : Y.card=n) (hz : Z.card=n) (hm : Fintype.card V=n+r)
    (hE : E.card ≤ 1) (he : e=false → E.card = 0)
    (inj : ∀ i ∉ E, ∀ j ∉ E, a i=a j → i=j)
    (hu : Damage.budget R u) (hn : Enough n (r+u) r e) :
    Control (live a R) X Y Z n (limit X E Y Z a R r u 1) (limit X E Y Z a R r u (beta (r+u))) := by
  classical
  have liveX : ∀ i, Most u (fun j => ¬R i j (a i+j)) := fun i => on_row hu i _
  have pos : 0 < n := by unfold Enough at hn; omega
  have cap1 : ∀ P, 1 ≤ cap (r+u) r P := fun P => (cap_bounds _ _ P).1
  have cap0 : ∀ P, 0 < cap (r+u) r P := fun P => lt_of_lt_of_le zero_lt_one (cap1 P)
  refine ⟨?_,?_,?_⟩
  · rintro (i|j|k)
    · exact bpos _
    · exact cap0 _
    · exact cap0 _
  · intro t c ht hc p box x
    obtain ⟨bx,by',bz⟩ := range ht hc.le box
    change Safe n t c _ _ ((n:ℚ)*p x - applyOp (live a R) X Y Z n p x)
    rcases x with i|j|k
    · rw [applyOp]
      by_cases hi : i ∈ X
      · rw [ite_eq_left hi]
        exact (row_safe hy hz hm liveX hn ht hc.le box i).1
      rw [ite_eq_right hi]
      exact outside pos ht hc le_rfl (bpos _) _
    · rw [applyOp]
      by_cases hj : j ∈ Y
      case neg =>
        rw [ite_eq_right hj]
        exact outside pos ht hc (cap1 _) (cap0 _) _
      rw [ite_eq_left hj]
      have bad : Most u (fun i => ¬R i j (a i+j)) :=
        Most.project (hu.2.1 j) Prod.fst (fun i => (i,a i+j)) (fun _ => rfl)
      have sub : ∀ i ∈ E, i ∈ X → a i+j ∈ Z → ¬ R i j (a i+j) →
          Box t c 1 1 (p (symb (a i+j))) := by
        intro i ie ix iz ok
        have q : goodZ X E Y a R (a i+j) := ⟨i,ie,ix,by simpa using hj,by simpa using ok⟩
        have t' := box (symb (a i+j))
        simpa only [symb,limit,cap,ite_eq_left (Or.inr q : r=0 ∨ _)] using t'
      have atj : Box t c (cap (r+u) r (goodY X E Z a R j)) (cap (r+u) r (goodY X E Z a R j))
          (p (col j)) := box _
      obtain ⟨M,D,hmd,h0,hd,heq,hcost⟩ := axis X E Z (fun i => a i + j) (fun i k => R i j k)
        (u:=u) hx hz hm (fun i hi i' hi' h => inj i hi i' hi' (add_right_cancel h))
        (bad.count _ (fun i hi h => h (mem_filter.mp hi).2)) _ _ _ atj bx bz sub
      have res := side_safety (g:=goodY X E Z a R j) hn (Nat.le_add_right r u) ht
        (show M+D ≤ r+u+1 by omega) (hd.trans hE) (fun h => Nat.eq_zero_of_le_zero (hd.trans (he h).le))
        h0 heq hcost
      have sw : (∑ i ∈ X, ∑ k ∈ Z, if k=a i+j ∧ ¬R i j k then p (col j)+p (row i)+p (symb k) else 0)
          = margin X Y Z (pay (live a R) p) (col j) := by
        simp only [margin,col,pay_live]
        apply sum_congr rfl
        intro i _
        rw [add_comm (p _) (p (row i))]
      rw [sw] at res
      rw [show ∀ a b c d : ℚ, a-(b-c-d) = a+c+d-b from fun _ _ _ _ => by ring]
      exact res
    · rw [applyOp]
      by_cases hk : k ∈ Z
      case neg =>
        rw [ite_eq_right hk]
        exact outside pos ht hc (cap1 _) (cap0 _) _
      rw [ite_eq_left hk]
      have bad : Most u (fun i => ¬R i (k-a i) k) :=
        Most.project (hu.2.2 k) Prod.fst (fun i => (i,k-a i)) (fun _ => rfl)
      have sub : ∀ i ∈ E, i ∈ X → k-a i ∈ Y → ¬ R i (k-a i) k →
          Box t c 1 1 (p (col (k-a i))) := by
        intro i ie ix iy ok
        have q : goodY X E Z a R (k-a i) := ⟨i,ie,ix,by simpa using hk,by simpa using ok⟩
        have t' := box (col (k-a i))
        simpa only [col,limit,cap,ite_eq_left (Or.inr q : r=0 ∨ _)] using t'
      have atk : Box t c (cap (r+u) r (goodZ X E Y a R k)) (cap (r+u) r (goodZ X E Y a R k))
          (p (symb k)) := box _
      obtain ⟨M,D,hmd,h0,hd,heq,hcost⟩ := axis X E Y (fun i => k-a i) (fun i j => R i j k)
        (u:=u) hx hy hm (fun i hi i' hi' h => inj i hi i' hi' (sub_right_inj.mp h))
        (bad.count _ (fun i hi h => h (mem_filter.mp hi).2)) _ _ _ atk bx by' sub
      have res := side_safety (g:=goodZ X E Y a R k) hn (Nat.le_add_right r u) ht
        (show M+D ≤ r+u+1 by omega) (hd.trans hE) (fun h => Nat.eq_zero_of_le_zero (hd.trans (he h).le))
        h0 heq hcost
      have sw : (∑ i ∈ X, ∑ j ∈ Y, if j=k-a i ∧ ¬R i j k then p (symb k)+p (row i)+p (col j) else 0)
          = margin X Y Z (pay (live a R) p) (symb k) := by
        simp only [margin,symb,pay_live]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        have he : (j = k-a i) ↔ k = a i+j := by rw [eq_sub_iff_add_eq',eq_comm]
        simp only [he]
        split
        · ac_rfl
        · rfl
      rw [sw] at res
      rw [show ∀ a b c d : ℚ, a-(b-c-d) = a+c+d-b from fun _ _ _ _ => by ring]
      exact res
  intro p h i hi
  change -1 < (n:ℚ) * p (row i) - applyOp (live a R) X Y Z n p (row i)
  rw [row,applyOp,ite_eq_left hi]
  exact lt_of_lt_of_le (by norm_num) ((row_safe hy hz hm liveX hn zero_le_one le_rfl h i).2 rfl)
end Primrose.Slack
