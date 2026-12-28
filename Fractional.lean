module

public import Balance
public import NeutralEstimates

@[expose] public section

/-! The full-support perturbation, for the range used by Theorem 2.
We solve twice over ℚ. One solution gives positive neutral weights.
The other compensates for giving one unit to every allowed edge.
Enlarge the first solution before normalizing the common margin. -/
namespace Primrose
open Finset Ten
namespace Balance
variable {I V : Type} {X : Finset I} {Y Z : Finset V} {n r : ℕ}

theorem common (hx : X.card = n) (hy : Y.card = n) (hz : Z.card = n) (hn : 0 < n)
    (w : Table I V) (u v t : ℚ)
    (hu : ∀ i ∈ X, margin X Y Z w (row i) = u)
    (hv : ∀ j ∈ Y, margin X Y Z w (col j) = v)
    (ht : ∀ k ∈ Z, margin X Y Z w (symb k) = t) :
    u = v ∧ u = t := by
  have ha : (∑ i ∈ X, ∑ j ∈ Y, ∑ k ∈ Z, w i j k) = (n:ℚ)*u := by
    change (∑ i ∈ X, margin X Y Z w (row i)) = _
    rw [sum_congr rfl hu, sum_const,hx,nsmul_eq_mul]
  have hb : (∑ j ∈ Y, ∑ i ∈ X, ∑ k ∈ Z, w i j k) = (n:ℚ)*v := by
    change (∑ j ∈ Y, margin X Y Z w (col j)) = _
    rw [sum_congr rfl hv, sum_const,hy,nsmul_eq_mul]
  have hc : (∑ k ∈ Z, ∑ i ∈ X, ∑ j ∈ Y, w i j k) = (n:ℚ)*t := by
    change (∑ k ∈ Z, margin X Y Z w (symb k)) = _
    rw [sum_congr rfl ht, sum_const,hz,nsmul_eq_mul]
  have nn : (n:ℚ) ≠ 0 := by positivity
  constructor
  · apply mul_left_cancel₀ nn
    rw [← ha,← hb, sum_comm (s := X)]
  · apply mul_left_cancel₀ nn
    rw [← ha,← hc,sum_comm (s := Z)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s := Y)]

variable [AddCommGroup V] [DecidableEq V] {a : I → V} {S : I → Finset V}

omit [DecidableEq V] in
theorem normalize (hx : X.card = n) (hy : Y.card = n) (hz : Z.card = n) (hn : 0 < n)
    (w : Table I V) (u v t : ℚ) (pos : 0 < u)
    (hu : ∀ i ∈ X, margin X Y Z w (row i) = u)
    (hv : ∀ j ∈ Y, margin X Y Z w (col j) = v)
    (ht : ∀ k ∈ Z, margin X Y Z w (symb k) = t)
    (supp : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z,
      (member a S i j k → 0 < w i j k) ∧ (¬member a S i j k → w i j k = 0)) :
    fractional true a S X Y Z := by
  obtain ⟨rfl,rfl⟩ := common hx hy hz hn w u v t hu hv ht
  have invp := inv_pos.mpr pos
  refine ⟨u⁻¹ • w,?_,?_,?_,?_⟩
  · intro i hi j hj k hk
    obtain ⟨hp,hz'⟩ := supp i hi j hj k hk
    simp only [Pi.smul_apply,smul_eq_mul]
    by_cases h : member a S i j k
    · have g := mul_pos invp (hp h)
      exact ⟨g.le,fun _ => h,fun _ _ => g⟩
    · rw [hz' h,mul_zero]
      exact ⟨le_rfl,fun f => (f rfl).elim,fun _ f => (h f).elim⟩
  · intro i hi
    change margin X Y Z _ (row i) = _
    rw [margin_smul,hu i hi,inv_mul_cancel₀ pos.ne']
  · intro j hj
    change margin X Y Z _ (col j) = _
    rw [margin_smul,hv j hj,inv_mul_cancel₀ pos.ne']
  · intro k hk
    change margin X Y Z _ (symb k) = _
    rw [margin_smul,ht k hk,inv_mul_cancel₀ pos.ne']

variable [Fintype I] [Fintype V] [DecidableEq I]

theorem weights (hx : X.card = n) (hy : Y.card = n) (hz : Z.card = n)
    (hn : 3*(r+1)<n) (h0 : ∀ i, 0 ∈ S i) (est : Estimates a X Y Z n r) :
    fractional true a S X Y Z := by
  classical
  let D : Table I V := fun i j k => if member a S i j k then 1 else 0
  obtain ⟨p,hp⟩ := solve est hn (fun _ => 1)
  obtain ⟨q,hq⟩ := solve est hn (margin X Y Z D)
  obtain ⟨pos,px⟩ := positive_row est hn hp
  let base := neutral a p
  let corr := neutral a q
  let ratio := fun e : I × V × V => corr e.1 e.2.1 e.2.2 / base e.1 e.2.1 e.2.2
  have hpX : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨i₀, _⟩ := hpX
  have : Nonempty (I × V × V) := ⟨i₀,0,0⟩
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
    have h : act a X Y Z n p (row i) = 1 := congrFun hp (row i)
    have g : act a X Y Z n q (row i) = margin X Y Z D (row i) := congrFun hq (row i)
    simp only [row,act,ite_eq_left hi] at h g
    unfold w A W J base corr
    rw [margin_add,margin_sub,margin_smul]
    unfold row
    rw [show margin X Y Z (neutral a p) (.inl i) = _ from sub_eq_iff_eq_add.mp
       (sub_eq_iff_eq_add.mp h)]
    linarith only [g]
  · intro j hj
    have h : act a X Y Z n p (col j) = 1 := congrFun hp (col j)
    have g : act a X Y Z n q (col j) = margin X Y Z D (col j) := congrFun hq (col j)
    simp only [col,act,ite_eq_left hj] at h g
    unfold w B U J base corr
    rw [margin_add,margin_sub,margin_smul]
    unfold col
    rw [show margin X Y Z (neutral a p) (.inr (.inl j)) = _ from sub_eq_iff_eq_add.mp
       (sub_eq_iff_eq_add.mp h)]
    linarith only [g]
  · intro k hk
    have h : act a X Y Z n p (symb k) = 1 := congrFun hp (symb k)
    have g : act a X Y Z n q (symb k) = margin X Y Z D (symb k) := congrFun hq (symb k)
    simp only [symb,act,ite_eq_left hk] at h g
    unfold w C U W base corr
    rw [margin_add,margin_sub,margin_smul]
    unfold symb
    rw [show margin X Y Z (neutral a p) (.inr (.inr k)) = _ from sub_eq_iff_eq_add.mp
       (sub_eq_iff_eq_add.mp h)]
    linarith only [g]
  intro i hi j _ k _
  change (member a S i j k → 0 < t*base i j k - corr i j k + D i j k) ∧
         (¬member a S i j k → t*base i j k - corr i j k + D i j k = 0)
  by_cases neutralEdge : k = a i + j
  · have present : member a S i j k := by
      rw [member,offset,neutralEdge,add_sub_cancel_right,sub_self]
      exact h0 i
    have hb : 0 < base i j k := by
      unfold base neutral
      rw [ite_eq_left neutralEdge]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (px i hi) (pos _)) (pos _)
    have ht : corr i j k / base i j k < t := by
      apply lt_of_le_of_lt (hmax (i,j,k) (mem_univ _))
      exact lt_of_le_of_lt (le_max_left ..) (by unfold t; linarith)
    have bigger := (div_lt_iff₀ hb).mp ht
    refine ⟨fun _ => ?_,fun hn => (hn present).elim⟩
    simp only [D,ite_eq_left present]
    linarith only [bigger]
  · by_cases edge : member a S i j k <;> simp [base,corr,neutral,neutralEdge,D,edge]
end Balance

open Balance
variable {I V : Type} [DecidableEq I] [Fintype I] [AddCommGroup V] [Fintype V] [DecidableEq V]
variable {a : I → V} {S : I → Finset V}

theorem positive_through_replacement (e : I ≃ V) (b : I)
    (ha : ∀ i, i ≠ b → a i = e i) (hz : ∀ i, 0 ∈ S i)
    (l : ℕ) (hsize : 4*l+4 ≤ Fintype.card V) : positiveThrough a S l := by
  intro T ht y z legal
  let n := Fintype.card V - T.card
  have hm := Fintype.card_congr e
  have hx : (univ \ T).card = n := by rw [card_univ_sdiff,hm]
  have hy : (univ \ T.image y).card = n := by
    rw [card_univ_sdiff,card_image_of_injOn legal.1]
  have hk : (univ \ T.image z).card = n := by
    rw [card_univ_sdiff,card_image_of_injOn legal.2.1]
  have hs : Fintype.card V = n+T.card := by unfold n;omega
  have room : 3*(T.card+1)<n := by omega
  exact weights hx hy hk room hz (neutral_estimates e b ha hx hy hk hs room)

end Primrose
