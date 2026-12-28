module

public import RealSpan

@[expose] public section

/-! External check on the exact content of RealSpan. This supplement is
independent of the rank proof. It proves equality to the ordinary surviving
balanced subspace, including the zero extension on all deleted vertices. -/
namespace Primrose.SignedPart
open Finset Balance Slack

variable {I V : Type} [DecidableEq I] [DecidableEq V] {X : Finset I} {Y Z : Finset V}
  {H : I → V → V → Prop}

def Balanced (X : Finset I) (Y Z : Finset V) (w : Plane I V) : Prop :=
  (∀ i ∉ X, w (row i) = 0) ∧ (∀ j ∉ Y, w (col j) = 0) ∧ (∀ k ∉ Z, w (symb k) = 0) ∧
  (∑ i ∈ X, w (row i)) = (∑ j ∈ Y, w (col j)) ∧
  (∑ i ∈ X, w (row i)) = (∑ k ∈ Z, w (symb k))

theorem exact_real_span (co : RealSpan H X Y Z) (w : Plane I V) :
    w ∈ Submodule.span ℝ {e | ∃ i ∈ X, ∃ j ∈ Y, ∃ k ∈ Z, H i j k ∧ e=edgeVector i j k}
      ↔ Balanced X Y Z w := by
  constructor
  · intro hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,hi,j,hj,k,hk,_,rfl⟩ := hv
      simp only [Balanced,edgeVector,unitV,row,col,symb,Pi.add_apply,Pi.single_apply,
        Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,ite_false,zero_add,add_zero]
      refine ⟨fun l hn => ?_,fun l hn => ?_,fun l hn => ?_,?_,?_⟩
      · rw [ite_eq_right (show l ≠ i by rintro rfl;exact hn hi)]
      · rw [ite_eq_right (show l ≠ j by rintro rfl;exact hn hj)]
      · rw [ite_eq_right (show l ≠ k by rintro rfl;exact hn hk)]
      · simp [hi,hj]
      · simp [hi,hk]
    | zero => simp [Balanced]
    | add x y _ _ hx hy =>
      obtain ⟨a,b,c,d,e⟩ := hx
      obtain ⟨f,g,h,i,j⟩ := hy
      simp only [Balanced,Pi.add_apply,sum_add_distrib]
      exact ⟨fun p q => by rw [a _ q,f _ q,add_zero],fun p q => by rw [b _ q,g _ q,add_zero],
        fun p q => by rw [c _ q,h _ q,add_zero],by rw [d,i],by rw [e,j]⟩
    | smul a v _ hv =>
      obtain ⟨x,y,z,u,w⟩ := hv
      simp only [Balanced,Pi.smul_apply,← smul_sum]
      exact ⟨fun p q => by rw [x _ q,smul_zero],fun p q => by rw [y _ q,smul_zero],
        fun p q => by rw [z _ q,smul_zero],by rw [u],by rw [w]⟩
  · rintro ⟨r,c,s,e₁,e₂⟩
    have h := co (fun i => w (row i)) (fun j => w (col j)) (fun k => w (symb k)) e₁ e₂
    convert h using 1
    funext v
    rcases v with i|j|k
    · by_cases hi : i ∈ X
      · simp [Finset.sum_apply,unitV,row,col,symb,Pi.single_apply,mul_ite,hi]
      · simp [Finset.sum_apply,unitV,row,col,symb,Pi.single_apply,mul_ite,hi,show w (.inl i)=0 from r _ hi]
    · by_cases hj : j ∈ Y
      · simp [Finset.sum_apply,unitV,row,col,symb,Pi.single_apply,mul_ite,hj]
      · simp [Finset.sum_apply,unitV,row,col,symb,Pi.single_apply,mul_ite,hj,show w (.inr (.inl j))=0 from c _ hj]
    · by_cases hk : k ∈ Z
      · simp [Finset.sum_apply,unitV,row,col,symb,Pi.single_apply,mul_ite,hk]
      · simp [Finset.sum_apply,unitV,row,col,symb,Pi.single_apply,mul_ite,hk,show w (.inr (.inr k))=0 from s _ hk]

end Primrose.SignedPart
