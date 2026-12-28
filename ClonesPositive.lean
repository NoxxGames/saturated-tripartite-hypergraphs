module

public import FibreError

@[expose] public section

namespace Primrose.CloneWeight
open Finset Host Slack Balance
variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {p r n : ℕ} {f g : I → G} {X Y Z : Finset I}

def Bound (H : I → I → I → Prop) (X Y Z : Finset I) (n : ℕ) (K : ℚ) : Prop :=
  ∀ b : ℚ, 0 ≤ b → ∀ P : vec I I, (∀ i, |P i| ≤ b) →
    ∀ v, |(n:ℚ)*P v - op H X Y Z n P v| ≤ K*b

variable {H : I → I → I → Prop}

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem ctl {K : ℚ} (h : Bound H X Y Z n K) (hn : 2*K < n) (hk : (0:ℚ) ≤ K) :
    Control H X Y Z n (fun _ => 2/(n:ℚ)) (fun _ => 1) := by
  have pos : (0:ℚ) < n := by linarith
  have val : (n:ℚ)*(2/(n:ℚ)) = 2 := mul_div_cancel₀ _ pos.ne'
  have small : K*(2/(n:ℚ)) < 1 := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ pos).mpr
    linarith
  refine ⟨fun _ => zero_lt_one,?_,?_⟩
  · intro t c ht hc P box v
    let b := (2/(n:ℚ))*t+c
    have nb : 0 ≤ 2/(n:ℚ)*t := by positivity
    have bp : 0≤b := by unfold b; linarith
    have bound : ∀ i, |P i| ≤ b := by
      intro i
      obtain ⟨lo,hi⟩ := box i
      apply abs_le.mpr
      unfold b
      constructor <;> linarith
    obtain ⟨lo,hi⟩ := abs_le.mp (h b bp P bound v)
    have h1 := mul_le_mul_of_nonneg_right small.le ht
    have h2 := mul_lt_mul_of_pos_right (show K < (n:ℚ) by linarith) hc
    have h3 := congrArg (fun x : ℚ => x*t) val
    unfold b at lo hi
    intro _
    constructor <;> linarith only [lo,hi,h1,h2,h3]
  intro P hP i _
  have bound : ∀ j, |P j| ≤ 2/(n:ℚ) := by
    intro j
    obtain ⟨lo,hi⟩ := hP j
    apply abs_le.mpr
    constructor <;> linarith [show 0 ≤ 2/(n:ℚ) by positivity]
  have low := (abs_le.mp (h _ (by positivity) P bound (row i))).1
  linarith

variable [AddCommGroup G] {a c w : I → G} {S : I → Finset G}

def allowed (a c w : I → G) (i j k : I) := a i + c j = w k

theorem adjust (Q : Prop) (P : Prop) [Decidable P] (t : ℚ) (h : Q ↔ P) :
    @ite ℚ Q (Classical.propDecidable Q) t 0 = if P then t else 0 := by
  by_cases x : P
  · rw [ite_eq_left (h.mpr x),ite_eq_left x]
  · rw [ite_eq_right (mt h.mp x),ite_eq_right x]

theorem fit (hx : X.card=n) (hy : Y.card=n) (hz : Z.card=n)
    (hm : Fintype.card G+p=n+r)
    (ha : Host.copies a (p+1)) (hc : Host.copies c p) (hw : Host.copies w p) :
    Bound (allowed a c w) X Y Z n (3*(eta r p:ℚ)) := by
  classical
  intro b hb P hP u
  have pos : 0 ≤ 3*(eta r p:ℚ)*b := by positivity
  change |(n:ℚ)*P u - applyOp (allowed a c w) X Y Z n P u| ≤ _
  rcases u with i|j|k
  · rw [applyOp]
    by_cases hi : i ∈ X
    case neg =>
      rw [ite_eq_right hi]
      simpa [row] using pos
    rw [ite_eq_left hi]
    let f := fun j => a i + c j
    have fC : copies f (p+1) := trans (weak_copies hc) (Equiv.addLeft (a i))
    have g := pair_estimate fC (weak_copies hw) hy hz hm _ _ _ hb (hP (row i))
       (fun j => hP (col j)) (fun k => hP (symb k))
    have eq : margin X Y Z (pay (allowed a c w) P) (row i) =
        ∑ j ∈ Y,∑ k ∈ Z, if f j=w k then P (row i)+P (col j)+P (symb k) else 0 := by
      refine sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => ?_))
      exact adjust _ _ _ Iff.rfl
    rw [eq,show ∀ x y z t : ℚ, x-(y-z-t) = x+z+t-y from fun _ _ _ _ => by ring]
    exact g
  · rw [applyOp]
    by_cases hj : j ∈ Y
    case neg =>
      rw [ite_eq_right hj]
      simpa [col] using pos
    rw [ite_eq_left hj]
    let f := fun i => a i+c j
    have fC : copies f (p+1) := trans ha (Equiv.addRight (c j))
    have g := pair_estimate fC (weak_copies hw) hx hz hm _ _ _ hb (hP (col j))
       (fun i => hP (row i)) (fun k => hP (symb k))
    have eq : margin X Y Z (pay (allowed a c w) P) (col j) =
        ∑ i ∈ X,∑ k ∈ Z, if f i=w k then P (col j)+P (row i)+P (symb k) else 0 := by
      refine sum_congr rfl (fun i _ => sum_congr rfl (fun k _ => ?_))
      rw [add_comm (P (col j)) (P (row i))]
      exact adjust _ _ _ Iff.rfl
    rw [eq,show ∀ x y z t : ℚ, x-(y-z-t) = x+z+t-y from fun _ _ _ _ => by ring]
    exact g
  · rw [applyOp]
    by_cases hk : k ∈ Z
    case neg =>
      rw [ite_eq_right hk]
      simpa [symb] using pos
    rw [ite_eq_left hk]
    let f := fun i => w k - a i
    have fC : copies f (p+1) := trans ha (Equiv.subLeft (w k))
    have g := pair_estimate fC (weak_copies hc) hx hy hm _ _ _ hb (hP (symb k))
       (fun i => hP (row i)) (fun j => hP (col j))
    have eq : margin X Y Z (pay (allowed a c w) P) (symb k) =
        ∑ i ∈ X,∑ j ∈ Y, if f i=c j then P (symb k)+P (row i)+P (col j) else 0 := by
      refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
      rw [show P (symb k)+P (row i)+P (col j) = P (row i)+P (col j)+P (symb k) by ac_rfl]
      apply adjust
      unfold allowed f
      rw [sub_eq_iff_eq_add',eq_comm]
    rw [eq,show ∀ x y z t : ℚ, x-(y-z-t) = x+z+t-y from fun _ _ _ _ => by ring]
    exact g

theorem padded_positive {T : Finset I} {y z : I → I}
    (card : Fintype.card I = Fintype.card G+p)
    (ha : Host.copies a (p+1)) (hc : Host.copies c p) (hw : Host.copies w p)
    (h0 : ∀ i,0 ∈ S i) (hl : Host.legal (Host.chart a c w S) T y z)
    (room : 12*(T.card+p+2) < Fintype.card I - T.card) :
    Host.fractional true (Host.chart a c w S) (univ \ T) (univ \ T.image y) (univ \ T.image z) := by
  let n := Fintype.card I - T.card
  have hx : (univ \ T).card = n := card_univ_sdiff _
  have hy : (univ \ T.image y).card = n := by rw [card_univ_sdiff,card_image_of_injOn hl.1]
  have hz : (univ \ T.image z).card = n := by rw [card_univ_sdiff,card_image_of_injOn hl.2.1]
  have pos : 0<n := by unfold n;omega
  have hi : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hm : Fintype.card G + p = n + T.card := by unfold n; omega
  have b := fit hx hy hz hm ha hc hw
  have hn : 2*(3*(eta T.card p:ℚ)) < n := by
    unfold eta n
    exact_mod_cast (show 2*(3*(2*(T.card+p+2))) < Fintype.card I - T.card by omega)
  have ctr := ctl b hn (by positivity)
  have ok : ∀ i j k, allowed a c w i j k → chart a c w S i j k := by
    intro i j k h
    change a i + c j = w k at h
    rw [chart,← h,add_sub_cancel_right,sub_self]
    exact h0 i
  obtain ⟨W,supp,marg⟩ := ctr.weights hx hy hz pos ok
  refine ⟨W,?_,marg⟩
  intro i it j jt k kt
  obtain ⟨p₁,n₁⟩ := supp i it j jt k kt
  by_cases h : chart a c w S i j k
  · exact ⟨(p₁ h).le,fun _ => h,fun _ => p₁⟩
  · rw [n₁ h]
    exact ⟨le_rfl,fun f => (f rfl).elim,fun _ f => (h f).elim⟩
end Primrose.CloneWeight
