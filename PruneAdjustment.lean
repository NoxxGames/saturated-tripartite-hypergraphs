module

public import PruneCount

@[expose] public section

namespace Primrose.Pruning
open Finset
variable {r : ℕ} {g : T r}

/-- The initial B weight in the paper, before transferring tau per column. -/
def before (g : T r) : Edge r → ℚ
  | .inl e => scaled g (.inl e)
  | .inr (.inl _) => 0
  | .inr (.inr y) => scaled g (.inr (.inr y)) + bQ r

def tau (r : ℕ) : ℚ := ((r:ℚ)+2)/(4*((r:ℚ)+1)*(2*(r:ℚ)+1))

lemma hit_iff (g y : T r) : y ∈ hits g ↔ ∃ i, out i = y+g := by
  simp only [hits,extra,mem_image,mem_univ,true_and,sub_eq_iff_eq_add]

lemma shift_formula (g y : T r) :
    before g (.inr (.inr y)) / denom r =
      1/2 - (if y ∈ hits g then (1:ℚ) else 0)/(2*((r:ℚ)+1)) - ((r:ℚ)-1)/(2*r+1) := by
  simp only [before,scaled,denom,fQ,tQ,bQ,q]
  split <;> field_simp <;> ring

lemma original_large (hr : 0 < r) (hg : 2*g = r-1) :
    UnitMargins (edge g) (fun e => before g e / denom r) ∧
    (∀ e, 0 ≤ before g e / denom r) := by
  have hd : 0 < denom r := by unfold denom fQ tQ; positivity
  constructor
  · apply unit_scaled hd
    intro p
    rw [← weight_identity hr hg p,Fintype.sum_sum_type,
      Fintype.sum_sum_type (fun e => scaled g e * cost p (edge g e))]
    apply congrArg (_ + ·)
    have he : (∑ y, p (Z (od (y-1)))) = ∑ z, p (Z (od z)) :=
      Equiv.sum_comp (Equiv.subRight 1) (fun z => p (Z (od z)))
    have hh : (∑ y : T r, cost p (face (.inr y))) = ∑ y : T r, cost p (face (.inl y)) := by
      simp only [face,cost,sum_add_distrib,he]
    simp only [Fintype.sum_sum_type,before,edge,Sum.elim_inr,add_mul,zero_mul,sum_const_zero,
      zero_add,sum_add_distrib,← mul_sum,hh]
    rw [add_comm,mul_sum]
    rfl
  · intro e
    apply div_nonneg _ hd.le
    rcases e with a | (y|y)
    · exact (scaled_pos _ _).le
    · exact le_rfl
    · exact add_nonneg (scaled_pos _ _).le (by unfold bQ; positivity)

lemma least_shift (g : T r) :
    IsLeast (Set.range fun y => before g (.inr (.inr y)) / denom r) (2*tau r) := by
  have hd : 0 < denom r := by unfold denom fQ tQ; positivity
  have he : 2*tau r = (bQ r + bQ r) / denom r := by
    change 2*(bQ r / denom r) = _
    ring
  rw [he]
  refine ⟨⟨extra g 0,?_⟩,?_⟩
  · have h : extra g 0 ∈ hits g := mem_image_of_mem _ (mem_univ _)
    simp only [before,scaled,h,ite_true,add_sub_cancel_right]
  · rintro _ ⟨y,rfl⟩
    apply div_le_div_of_nonneg_right _ hd.le
    simp only [before,scaled]
    have h : 0 < q r := by unfold q; positivity
    split <;> linarith

lemma least_adjusted (g : T r) :
    IsLeast (Set.range fun e => scaled g e / denom r) (tau r) := by
  have hd : 0 < denom r := by unfold denom fQ tQ; positivity
  refine ⟨⟨.inr (.inl 0),rfl⟩,?_⟩
  rintro _ ⟨e,rfl⟩
  change bQ r / denom r ≤ _
  apply div_le_div_of_nonneg_right _ hd.le
  rcases e with (a|b|c) | (y|y) <;> simp only [scaled,q,bQ,fQ] <;>
    first | (split <;> linarith [Nat.cast_nonneg (α:=ℚ) r]) | linarith [Nat.cast_nonneg (α:=ℚ) r]

def quarters : Edge 1 → ℚ
  | .inl _ => 1
  | .inr (.inl y) => if y = 2 then 0 else 1
  | .inr (.inr y) => if y = 1 then 0 else 1

lemma original_small :
    UnitMargins (edge (1:T 1)) (fun e => quarters e / 4) ∧ (∀ e, 0 ≤ quarters e / 4) := by
  constructor
  · apply unit_scaled (by norm_num : (0:ℚ) < 4)
    intro p
    rw [total_prices]
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,
      sum_three,sum_two,sum_void,edge,Sum.elim_inl,Sum.elim_inr,face,core,quarters,cost,
      disp,Option.getD_none,Option.getD_some]
    simp only [show win (0:I 1) = 1 by decide,show win (1:I 1) = 2 by decide,
      show out (0:I 1) = 2 by decide,show out (1:I 1) = 0 by decide,
      show (1:T 1)+1 = 2 by decide,show (1:T 1)+2 = 0 by decide,
      show (2:T 1)+1 = 0 by decide,show (2:T 1)+2 = 1 by decide,
      show (0:T 1)-1 = 2 by decide,show (0:T 1)-2 = 1 by decide,
      show (2:T 1)-1 = 1 by decide,sub_self,add_zero,sub_zero]
    simp only [show (0:T 1) ≠ 2 by decide,show (0:T 1) ≠ 1 by decide,
      show (2:T 1) ≠ 1 by decide,show (1:T 1) ≠ 2 by decide,↓reduceIte]
    ring
  · rintro (e|(y|y)) <;> simp only [quarters] <;> (try split) <;> norm_num

lemma least_small : IsLeast (Set.range fun e => eight e / 8) (1/8) := by
  refine ⟨⟨.inr (.inl 1),?_⟩,?_⟩
  · simp [eight,one_ne (show 0 < 1 by decide)]
  · rintro _ ⟨(⟨a,b⟩|c)|(y|y),rfl⟩ <;> simp only [eight] <;> (try split_ifs) <;> norm_num

/-- Every surviving even row has at least one removed neutral edge. -/
theorem even_neutral (hr : 0 < r) (g : T r) (x : Option (Reg r)) :
    ∃ i k, raw g (.inr x,ev i,ev k) ∧ out k = (rx (.inr x)).2 + win i := by
  obtain ⟨j,hj⟩ := evenRow_onto hr x
  rw [← hj]
  let a : Fin (width r j.val) := ⟨0,by unfold width; omega⟩
  have hd := diag_index j a
  refine ⟨_,_,(diag_raw hr g _ _ _).mpr (.inl hd),?_⟩
  have he : (rx (evenRow j)).2 = delta j := by
    unfold evenRow
    split
    · rfl
    next h =>
      change (-1:T r) = _
      rw [delta,← Nat.cast_succ,show j.val.succ = r by omega,two_r]
  rw [he,diag_eq]
  exact hd



end Primrose.Pruning
