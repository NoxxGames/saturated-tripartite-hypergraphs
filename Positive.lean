module

public import Weighted

@[expose] public section

namespace Primrose.Slack
open Finset Balance

variable {I V : Type} {X : Finset I} {Y Z : Finset V} {n : ℕ}
variable {H E : I → V → V → Prop}

def Positive (E : I → V → V → Prop) (X : Finset I) (Y Z : Finset V) : Prop :=
  ∃ w : I → V → V → ℚ,
    (∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z,
      (E i j k → 0 < w i j k) ∧ (¬ E i j k → w i j k = 0)) ∧
    (∀ i ∈ X, (∑ j ∈ Y, ∑ k ∈ Z, w i j k) = 1) ∧
    (∀ j ∈ Y, (∑ i ∈ X, ∑ k ∈ Z, w i j k) = 1) ∧
    (∀ k ∈ Z, (∑ i ∈ X, ∑ j ∈ Y, w i j k) = 1)

theorem normalize (hx : X.card = n) (hy : Y.card = n) (hz : Z.card = n) (hn : 0 < n)
    (w : Table I V) (u v t : ℚ) (pos : 0 < u)
    (hu : ∀ i ∈ X, margin X Y Z w (row i) = u)
    (hv : ∀ j ∈ Y, margin X Y Z w (col j) = v)
    (ht : ∀ k ∈ Z, margin X Y Z w (symb k) = t)
    (supp : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z,
      (E i j k → 0 < w i j k) ∧ (¬E i j k → w i j k = 0)) :
    Positive E X Y Z := by
  obtain ⟨rfl,rfl⟩ := common hx hy hz hn w u v t hu hv ht
  have invp := inv_pos.mpr pos
  refine ⟨u⁻¹ • w,?_,?_,?_,?_⟩
  · intro i hi j hj k hk
    obtain ⟨hp,hz'⟩ := supp i hi j hj k hk
    simp only [Pi.smul_apply,smul_eq_mul]
    refine ⟨fun h => mul_pos invp (hp h),fun h => by rw [hz' h,mul_zero]⟩

  · intro i hi
    change margin X Y Z _ (row i) = _
    rw [margin_smul,hu i hi,inv_mul_cancel₀ pos.ne']
  · intro j hj
    change margin X Y Z _ (col j) = _
    rw [margin_smul,hv j hj,inv_mul_cancel₀ pos.ne']
  · intro k hk
    change margin X Y Z _ (symb k) = _
    rw [margin_smul,ht k hk,inv_mul_cancel₀ pos.ne']

variable [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] [Nonempty V]

theorem Control.weights {l v : vec I V} (hx : X.card = n) (hy : Y.card = n) (hz : Z.card = n)
    (hn : 0<n) (h0 : ∀ i j k, H i j k → E i j k) (est : Control H X Y Z n l v) :
    Positive E X Y Z := by
  classical
  let D : Table I V := fun i j k => if E i j k then 1 else 0
  obtain ⟨p,hp⟩ := est.solve (fun _ => 1)
  obtain ⟨q,hq⟩ := est.solve (margin X Y Z D)
  obtain ⟨pos,px⟩ := est.solution hp
  let base := pay H p
  let corr := pay H q
  let ratio := fun e : I × V × V => corr e.1 e.2.1 e.2.2 / base e.1 e.2.1 e.2.2
  have hpX : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨i₀, _⟩ := hpX
  have : Nonempty (I × V × V) := ⟨i₀,Classical.arbitrary _,Classical.arbitrary _⟩
  obtain ⟨top,_,hmax⟩ := exists_max_image univ ratio univ_nonempty
  let U := fun f : vec I V => ∑ i ∈ X, f (row i)
  let W := fun f : vec I V => ∑ j ∈ Y, f (col j)
  let J := fun f : vec I V => ∑ k ∈ Z, f (symb k)
  let t := max (ratio top) (max (W q + J q) 0) + 1
  have tt : 0 < t := by
    have h : 0 ≤ max (ratio top) (max (W q+J q) 0) := le_trans (le_max_right ..) (le_max_right ..)
    unfold t
    linarith
  have ww : W q + J q < t := by
    have h : W q + J q ≤ max (ratio top) (max (W q+J q) 0) := le_trans (le_max_left ..) (le_max_right ..)
    unfold t
    linarith
  let w : Table I V := t • base - corr + D
  let A := t*(1+W p+J p) - W q - J q
  let B := t*(1+U p+J p) - U q - J q
  let C := t*(1+U p+W p) - U q - W q
  have Ap : 0 < A := by
    have wn : 0 ≤ W p := sum_nonneg fun _ _ => pos _
    have jn : 0 ≤ J p := sum_nonneg fun _ _ => pos _
    unfold A
    nlinarith [mul_nonneg tt.le wn,mul_nonneg tt.le jn]
  refine normalize hx hy hz (by omega) w A B C Ap ?_ ?_ ?_ ?_
  · intro i hi
    have h : applyOp H X Y Z n p (row i) = 1 := congrFun hp (row i)
    have g : applyOp H X Y Z n q (row i) = margin X Y Z D (row i) := congrFun hq (row i)
    simp only [row,applyOp,ite_eq_left hi] at h g
    unfold w A W J base corr
    rw [margin_add,margin_sub,margin_smul]
    unfold row
    rw [show margin X Y Z (pay H p) (.inl i) = _ from sub_eq_iff_eq_add.mp
       (sub_eq_iff_eq_add.mp h)]
    linarith only [g]
  · intro j hj
    have h : applyOp H X Y Z n p (col j) = 1 := congrFun hp (col j)
    have g : applyOp H X Y Z n q (col j) = margin X Y Z D (col j) := congrFun hq (col j)
    simp only [col,applyOp,ite_eq_left hj] at h g
    unfold w B U J base corr
    rw [margin_add,margin_sub,margin_smul]
    unfold col
    rw [show margin X Y Z (pay H p) (.inr (.inl j)) = _ from sub_eq_iff_eq_add.mp
       (sub_eq_iff_eq_add.mp h)]
    linarith only [g]
  · intro k hk
    have h : applyOp H X Y Z n p (symb k) = 1 := congrFun hp (symb k)
    have g : applyOp H X Y Z n q (symb k) = margin X Y Z D (symb k) := congrFun hq (symb k)
    simp only [symb,applyOp,ite_eq_left hk] at h g
    unfold w C U W base corr
    rw [margin_add,margin_sub,margin_smul]
    unfold symb
    rw [show margin X Y Z (pay H p) (.inr (.inr k)) = _ from sub_eq_iff_eq_add.mp
       (sub_eq_iff_eq_add.mp h)]
    linarith only [g]
  intro i hi j _ k _
  change (E i j k → 0 < t*base i j k - corr i j k + D i j k) ∧
         (¬E i j k → t*base i j k - corr i j k + D i j k = 0)
  by_cases neutralEdge : H i j k
  · have present : E i j k := h0 i j k neutralEdge
    have hb : 0 < base i j k := by
      unfold base pay
      rw [ite_eq_left neutralEdge]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (px i hi) (pos _)) (pos _)
    have ht : corr i j k / base i j k < t := by
      apply lt_of_le_of_lt (hmax (i,j,k) (mem_univ _))
      exact lt_of_le_of_lt (le_max_left ..) (by unfold t; linarith)
    have bigger := (div_lt_iff₀ hb).mp ht
    refine ⟨fun _ => ?_,fun hn => (hn present).elim⟩
    simp only [D,ite_eq_left present]
    linarith only [bigger]
  · by_cases edge : E i j k <;> simp [base,corr,pay,neutralEdge,D,edge]


end Primrose.Slack
