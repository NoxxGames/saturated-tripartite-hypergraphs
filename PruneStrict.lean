module

public import PruneWeights

@[expose] public section

namespace Primrose.Pruning
open Finset

/-- The exceptional eight-unit table. The extra odd row stays distinct. -/
def eight : Edge 1 → ℚ
  | .inl (.inl (j,i)) =>
    if j = some 0 then (if i = 0 then 3 else 1)
    else if j = some 2 then (if i = 0 then 1 else 3)
    else 2
  | .inl (.inr _) => 2
  | .inr (.inl y) => if y = 0 then 2 else 1
  | .inr (.inr y) => if y = 0 then 2 else 1

lemma eight_pos (e : Edge 1) : 0 < eight e := by
  rcases e with (⟨j,i⟩|d) | (y|y) <;> simp only [eight] <;> (try split_ifs) <;> norm_num

lemma sum_three (f : T 1 → ℚ) : ∑ z, f z = f 0 + (f 1 + f 2) := by
  rw [show (univ : Finset (T 1)) = {0,1,2} by decide,
    sum_insert (by decide),sum_insert (by decide),sum_singleton]

lemma sum_two (f : I 1 → ℚ) : ∑ i, f i = f 0 + f 1 := Fin.sum_univ_two f

lemma sum_void (f : Reg 1 → ℚ) : ∑ i, f i = 0 := by
  change (∑ i : Fin 0, f i) = 0
  simp

lemma eight_identity (p : Node 1 → ℚ) :
    (∑ e, eight e * cost p (edge 1 e)) = 8 * ∑ v, p v := by
  rw [total_prices]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,
    sum_three,sum_two,sum_void,edge,Sum.elim_inl,Sum.elim_inr,face,core,eight,cost,
    disp,Option.getD_none,Option.getD_some]
  simp only [show win (0:I 1) = 1 by decide,show win (1:I 1) = 2 by decide,
    show out (0:I 1) = 2 by decide,show out (1:I 1) = 0 by decide,
    show (1:T 1)+1 = 2 by decide,show (1:T 1)+2 = 0 by decide,
    show (2:T 1)+1 = 0 by decide,show (2:T 1)+2 = 1 by decide,
    show (0:T 1)-1 = 2 by decide,show (0:T 1)-2 = 1 by decide,
    show (2:T 1)-1 = 1 by decide,sub_self,add_zero,sub_zero]
  simp only [Option.some.injEq,show (none:J 1) ≠ some 0 by decide,
    show (none:J 1) ≠ some 2 by decide,
    show (2:T 1) ≠ 0 by decide,show (1:T 1) ≠ 0 by decide,
    show (1:T 1) ≠ 2 by decide,show (1:I 1) ≠ 0 by decide,
    ↓reduceIte]
  ring

/-- A strictly positive solution on all retained edges at once. -/
theorem strict_solution {r : ℕ} (hr : 0 < r) {g : T r} (hg : Valid g) :
    ∃ w : Edge r → ℚ, UnitMargins (edge g) w ∧ ∀ e, 0 < w e := by
  rcases hg with ⟨rfl,rfl⟩|⟨_,h⟩
  · exact ⟨_,unit_scaled (by norm_num : (0:ℚ) < 8) eight_identity,
      fun e => div_pos (eight_pos e) (by norm_num)⟩
  · have hd : 0 < denom r := by unfold denom fQ tQ; positivity
    exact ⟨_,unit_scaled hd (weight_identity hr h),fun e => div_pos (scaled_pos g e) hd⟩


end Primrose.Pruning
