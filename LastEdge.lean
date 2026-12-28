module

public import PowerCertificate

@[expose] public section

/-! One extra permitted deletion with an intact repeated row.
Scale the two original rows by opposite corrections. -/

namespace Primrose.SignedPart
open Finset Ten
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
variable {R : I → V → V → Prop} {u : ℕ}

def once (R : I → V → V → Prop) (i : I) (b c : V) (x : I) (y z : V) : Prop :=
  R x y z ∨ (x=i ∧ y=b ∧ z=c)

theorem once_budget (hu : Damage.budget R u) (i : I) (b c : V) :
    Damage.budget (once R i b c) (u+1) := by
  classical
  unfold Damage.budget
  refine ⟨fun x => ?_,fun y => ?_,fun z => ?_⟩
  · let B := univ.filter (fun p : V × V => R x p.1 p.2)
    have h : B.card ≤ u := hu.1 x
    refine (card_le_card ?_).trans ((card_insert_le (b,c) B).trans (Nat.add_le_add_right h _))
    rintro ⟨y,z⟩ h'
    rcases (mem_filter.mp h').2 with h₀|⟨_,hy,hz⟩
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h₀⟩)
    · exact mem_insert.mpr (Or.inl (Prod.ext hy hz))
  · let B := univ.filter (fun p : I × V => R p.1 y p.2)
    have h : B.card ≤ u := hu.2.1 y
    refine (card_le_card ?_).trans ((card_insert_le (i,c) B).trans (Nat.add_le_add_right h _))
    rintro ⟨x,z⟩ h'
    rcases (mem_filter.mp h').2 with h₀|⟨hx,_,hz⟩
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h₀⟩)
    · exact mem_insert.mpr (Or.inl (Prod.ext hx hz))
  · let B := univ.filter (fun p : I × V => R p.1 p.2 z)
    have h : B.card ≤ u := hu.2.2 z
    refine (card_le_card ?_).trans ((card_insert_le (i,b) B).trans (Nat.add_le_add_right h _))
    rintro ⟨x,y⟩ h'
    rcases (mem_filter.mp h').2 with h₀|⟨hx,hy,_⟩
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h₀⟩)
    · exact mem_insert.mpr (Or.inl (Prod.ext hx hy))

variable [AddCommGroup V] {a : I → V} {S : I → Finset V}

/-- Equal twin mass p at the deleted point. On other points move the
fraction p/(m-p) of the good twin's old mass back to the injured row. -/
theorem twin_transfer (i j : I) (b c : V) (hne : i ≠ j) (w : I → V → V → ℚ)
    {m : ℚ} (hp : 0 < w i b c) (small : 2*w i b c < m)
    (tw : ∀ y z, w i y z = w j y z)
    (supp : ∀ x y z, (survives a S R x y z → 0 < w x y z) ∧
      (¬ survives a S R x y z → w x y z = 0))
    (hr : ∀ x, (∑ y, ∑ z, w x y z) = m)
    (hc : ∀ y, (∑ x, ∑ z, w x y z) = m)
    (hs : ∀ z, (∑ x, ∑ y, w x y z) = m) :
    Damage.positive a S ∅ (fun _ => 0) (fun _ => 0) (once R i b c) := by
  let p := w i b c
  have h₀ : 0 < p := hp
  have h₁ : p < m-p := by unfold p;linarith
  have h₂ : 0 < m-p := h₀.trans h₁
  let r := p/(m-p)
  have rpos : 0 < r := div_pos h₀ h₂
  have rlt : r < 1 := (div_lt_one h₂).mpr h₁
  let d := fun y z => r*w i y z - if y=b then (if z=c then (1+r)*p else 0) else 0
  have spot : d b c = -p := by simp [d,p]; ring
  have off (y z) (h : ¬(y=b ∧ z=c)) : d y z = r*w i y z := by
    by_cases e : y=b
    · simp [d,e,show z ≠ c from fun h' => h ⟨e,h'⟩]
    · simp [d,e]
  have total : (∑ y, ∑ z, d y z) = 0 := by
    have eq : r*(m-p) = p := div_mul_cancel₀ p h₂.ne'
    simp only [d,sum_sub_distrib,← mul_sum,hr,sum_ite_irrel]
    simp
    linarith
  let d' := fun (x : I) (y z : V) => (if x=i then d y z else 0) - (if x=j then d y z else 0)
  let v := fun x y z => w x y z + d' x y z
  have sumx (y z : V) : ∑ x, d' x y z = 0 := by simp [d',sum_sub_distrib]
  have sums (x : I) : ∑ y, ∑ z, d' x y z = 0 := by
    simp [d',sum_sub_distrib,sum_ite_irrel,total]
  apply positive_of_uniform (show 0<m by linarith) v
  · intro x y z
    have base := supp x y z
    have old (hn : x ≠ i) : survives a S (once R i b c) x y z ↔ survives a S R x y z := by
      simp [survives,once,hn]
    by_cases xi : x=i
    · subst x
      by_cases eq : y=b ∧ z=c
      · obtain ⟨rfl,rfl⟩ := eq
        simp [survives,once,v,d',spot,hne,p]
      · have same : survives a S (once R i b c) i y z ↔ survives a S R i y z := by
          simp [survives,once,eq]
        rw [same]
        simp only [v,d',ite_true,ite_eq_right hne,sub_zero,off _ _ eq]
        exact ⟨fun h => add_pos (base.1 h) (mul_pos rpos (base.1 h)),fun h => by simp [base.2 h]⟩
    · rw [old xi]
      by_cases xj : x=j
      · subst x
        simp only [v,d',ite_true,ite_eq_right xi,zero_sub]
        by_cases eq : y=b ∧ z=c
        · obtain ⟨rfl,rfl⟩ := eq
          have hj : w j y z = p := (tw y z).symm
          rw [spot,hj,neg_neg]
          exact ⟨fun _ => add_pos h₀ h₀,fun h => (h₀.ne' (hj.symm.trans (base.2 h))).elim⟩
        · rw [off y z eq,tw y z,← sub_eq_add_neg]
          exact ⟨fun h => sub_pos.mpr (by simpa using mul_lt_mul_of_pos_right rlt (base.1 h)),
            fun h => by simp [base.2 h]⟩
      · simpa [v,d',xi,xj] using base
  · intro x
    simp only [v,sum_add_distrib,hr,sums,add_zero]
  · intro y
    simp only [v,sum_add_distrib,hc]
    rw [sum_comm (s:=univ) (f:=fun x z => d' x y z)]
    simp [sumx]
  · intro z
    simp only [v,sum_add_distrib,hs]
    rw [sum_comm (s:=univ) (f:=fun x y => d' x y z)]
    simp [sumx]

end Primrose.SignedPart
