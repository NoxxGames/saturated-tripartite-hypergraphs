module

public import DegreeOne
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! A single obstruction in any abelian group suffices to rule out signed
feasibility. For unpinned supports no orientation trick is implicit in the
definition: every integer weight enters with the same sign in all margins. -/

namespace Primrose.SignedPart
open Finset Ten

variable {I V W : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    [AddCommGroup V] [AddCommGroup W]
    {a : I → V} {S : I → Finset V} {R : I → V → V → Prop}

omit [DecidableEq I] [DecidableEq V] [AddCommGroup V] in
theorem weighted_sum {w : I → V → V → ℤ} (f : I → W) (g h : V → W)
    (hr : ∀ i, (∑ j, ∑ k, w i j k) = 1)
    (hc : ∀ j, (∑ i, ∑ k, w i j k) = 1)
    (hs : ∀ k, (∑ i, ∑ j, w i j k) = 1) :
    (∑ i, ∑ j, ∑ k, w i j k • (f i + g j - h k)) =
       (∑ i, f i) + (∑ j, g j) - (∑ k, h k) := by
  have row : (∑ i, ∑ j, ∑ k, w i j k • f i) = ∑ i, f i := by
    simp only [← sum_smul,hr,one_zsmul]
  have col : (∑ i, ∑ j, ∑ k, w i j k • g j) = ∑ j, g j := by
    rw [sum_comm]
    simp only [← sum_smul,hc,one_zsmul]
  have sym : (∑ i, ∑ j, ∑ k, w i j k • h k) = ∑ k, h k := by
    have swap (i : I) : (∑ j, ∑ k, w i j k • h k) = ∑ k, ∑ j, w i j k • h k := sum_comm
    simp_rw [swap]
    rw [sum_comm]
    simp only [← sum_smul,hs,one_zsmul]
  simp only [smul_sub,smul_add,sum_add_distrib,sum_sub_distrib,row,col,sym]

theorem obstruction (f : I → W) (g h : V → W) (law : Laws (survives a S R) f g h)
    (bad : (∑ i, f i) + (∑ j, g j) - (∑ k, h k) ≠ 0) : ¬ unit a S R := by
  rintro ⟨w,hw,hr,hc,hs⟩
  simp only [image_empty,notMem_empty,ite_false] at hr hc hs
  apply bad
  rw [← weighted_sum f g h hr hc hs]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  by_cases he : w i j k = 0
  · rw [he,zero_zsmul]
  obtain ⟨_,_,_,hy,hz⟩ := hw i j k he
  rw [law i j k ⟨hy,hz⟩,sub_self,smul_zero]

namespace Lift

/- An edge at the coarse level fixes the difference on the fibre through a
label depending on the physical row and three coarse indices. -/
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [AddCommGroup A] [AddCommGroup B]

def coarseLift (b : A × B → A → A → B) (w : A → A → A → ℕ)
    (i j k : A × B) : ℚ :=
  if k.2 = j.2 + b i j.1 k.1 then w i.1 j.1 k.1 else 0

omit [AddCommGroup A] [DecidableEq A] in
theorem lift_totals (b : A × B → A → A → B) (w : A → A → A → ℕ)
    (m : ℕ)
    (hr : ∀ i, (∑ j, ∑ k, w i j k) = m)
    (hc : ∀ j, (∑ i, ∑ k, w i j k) = m)
    (hs : ∀ k, (∑ i, ∑ j, w i j k) = m) :
    (∀ i, (∑ j, ∑ k, coarseLift b w i j k) = Fintype.card B * (m:ℚ)) ∧
    (∀ j, (∑ i, ∑ k, coarseLift b w i j k) = Fintype.card B * (m:ℚ)) ∧
    (∀ k, (∑ i, ∑ j, coarseLift b w i j k) = Fintype.card B * (m:ℚ)) := by
  have hi (i : A × B) (j : A × B) :
      (∑ k, coarseLift b w i j k) = ∑ l, (w i.1 j.1 l : ℚ) := by
    rw [Fintype.sum_prod_type]
    simp [coarseLift]
  have hj (i : A × B) (k : A × B) :
      (∑ j, coarseLift b w i j k) = ∑ l, (w i.1 l k.1 : ℚ) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    unfold coarseLift
    dsimp only
    simp_rw [← sub_eq_iff_eq_add]
    simp
  refine ⟨?_,?_,?_⟩
  · intro i
    simp_rw [hi]
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,← Nat.cast_sum,hr]
  · intro j
    simp_rw [hi]
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,← Nat.cast_sum,hc]
  · intro k
    simp_rw [hj]
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,← Nat.cast_sum,hs]

end Lift

theorem positive_of_uniform {M : ℚ} (hm : 0 < M) (w : I → V → V → ℚ)
    (hsupp : ∀ i j k, (survives a S R i j k → 0 < w i j k) ∧
                      (¬ survives a S R i j k → w i j k = 0))
    (hr : ∀ i, (∑ j, ∑ k, w i j k) = M)
    (hc : ∀ j, (∑ i, ∑ k, w i j k) = M)
    (hs : ∀ k, (∑ i, ∑ j, w i j k) = M) :
    Damage.positive a S ∅ (fun _ => 0) (fun _ => 0) R := by
  unfold Damage.positive
  simp only [image_empty,sdiff_empty,mem_univ,forall_const]
  refine ⟨fun i j k => M⁻¹ * w i j k,?_,?_,?_,?_⟩
  · intro i j k
    exact ⟨fun e => mul_pos (inv_pos.mpr hm) ((hsupp i j k).1 e),
      fun e => by dsimp only; rw [(hsupp i j k).2 e,mul_zero]⟩
  · intro i
    simp_rw [← mul_sum,hr,inv_mul_cancel₀ hm.ne']
  · intro j
    simp_rw [← mul_sum,hc,inv_mul_cancel₀ hm.ne']
  · intro k
    simp_rw [← mul_sum,hs,inv_mul_cancel₀ hm.ne']

end Primrose.SignedPart
