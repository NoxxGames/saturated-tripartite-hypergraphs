module

public import CoarseCases

@[expose] public section

namespace Primrose.SignedPart.Lift
open Finset Ten Pattern

variable {s : ℕ} [NeZero s]

theorem two_sum_zero {G : Type} [Fintype G] [AddCommGroup G] :
    (∑ x : G, x) + (∑ x : G, x) = 0 := by
  have h := Equiv.sum_comp (Equiv.neg G) id
  have e : ∑ x : G, -x = ∑ x : G, x := h
  rw [sum_neg_distrib] at e
  exact (congrArg (fun x => x + ∑ y : G, y) e.symm).trans (neg_add_cancel _)

theorem cyclic_sum_even (he : Even s) :
    (∑ x : ZMod s, x) = ((s/2 : ℕ) : ZMod s) := by
  have hs : s ≠ 0 := NeZero.ne _
  have h₁ : 2 ∣ s := even_iff_two_dvd.mp he
  have eq : (∑ x : ZMod s, x) = ∑ j ∈ range s, (j : ZMod s) := by
    refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt)
      (fun _ _ _ _ h => ZMod.val_injective s h)
      (fun j hj => ⟨(j:ZMod s),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hj)⟩)
      (fun i _ => (ZMod.natCast_zmod_val i).symm)
  rw [eq,← Nat.cast_sum,sum_range_id,Nat.mul_comm s, Nat.mul_div_assoc _ h₁,
      Nat.cast_mul,Nat.cast_sub (show 1 ≤ s by omega),ZMod.natCast_self,Nat.cast_one,
      zero_sub,neg_mul,one_mul]
  have z : ((s/2 : ℕ) : ZMod s) + ((s/2 : ℕ) : ZMod s) = 0 := by
    rw [← Nat.cast_add,show s/2+s/2=s by omega,ZMod.natCast_self]
  exact neg_eq_of_add_eq_zero_right z

def change4 (x : Board (ZMod 4) s) : ZMod s :=
  x.2 + if x = 0 then 4 else 0

theorem four_total : (∑ i : Board (ZMod 4) s, change4 i) = (4 : ZMod s) := by
  have h' : ∑ i : Board (ZMod 4) s, i.2 = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,ZMod.card]
    have h := two_sum_zero (G:=ZMod s)
    rw [show 4 = 2 * 2 from rfl,mul_smul,show 2 • (∑ x : ZMod s, x) = 0 by rw [two_smul,h],nsmul_zero]
  unfold change4
  rw [sum_add_distrib,h',zero_add]
  simp

theorem three_total (he : Even s) :
    (∑ i : Board (ZMod 3) s, i.2) = ((s/2 : ℕ) : ZMod s) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,ZMod.card]
  rw [show 3 = 2+1 from rfl,add_smul,two_smul,two_sum_zero,zero_add,one_smul,
    cyclic_sum_even he]

theorem coarse_charge {A : Type} [AddCommGroup A] [Fintype A]
    (P : Pattern A) (κ : Board A s → ZMod s) (hb : ∑ i, P.b i = 0) :
    target (P.base κ) = (0,-∑ x, κ x) := by
  unfold target
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_neg,Prod.fst_sum,Fintype.sum_prod_type]
    simp only [base,sum_const,card_univ,sum_nsmul,hb,nsmul_zero,neg_zero]
  · rw [Prod.snd_neg,Prod.snd_sum]
    rfl

theorem four_charge :
    target (four.base (s:=s) change4) ∈ generated four.lists univ := by
  rw [coarse_charge four _ (by decide +kernel),four_total]
  let i : Board (ZMod 4) s := (1,0)
  have inG : ((1,1) : Board (ZMod 4) s) ∈
      generated (four.lists (s:=s)) univ := by
    apply AddSubgroup.subset_closure (k:={x | ∃ j ∈ univ, x ∈ four.lists j})
    refine ⟨i,mem_univ _, mem_insert.mpr (Or.inr (mem_singleton.mpr ?_))⟩
    apply Prod.ext
    · change (1 : ZMod 4) = 2 - b4 1
      decide
    · change (1 : ZMod s) = -((fourDigit 1 : ℤ) : ZMod s)
      rw [show fourDigit 1 = -1 by decide]
      simp
  have h := (generated (four.lists (s:=s)) univ).neg_mem
    ((generated (four.lists (s:=s)) univ).nsmul_mem inG 4)
  rw [Prod.smul_mk,show (4:ℕ) • (1:ZMod 4) = 0 by decide,
      nsmul_eq_mul,mul_one,Prod.neg_mk,neg_zero] at h
  simpa using h

theorem three_charge (he : Even s) :
    target (three.base (s:=s) Prod.snd) ∈ generated three.lists univ := by
  rw [coarse_charge three _ (by decide +kernel),three_total he]
  let i : Board (ZMod 3) s := (1,0)
  have inG : ((-1,-1) : Board (ZMod 3) s) ∈
      generated (three.lists (s:=s)) univ := by
    apply AddSubgroup.subset_closure (k:={x | ∃ j ∈ univ, x ∈ three.lists j})
    refine ⟨i,mem_univ _,mem_insert.mpr (Or.inr (mem_singleton.mpr ?_))⟩
    apply Prod.ext
    · change (-1 : ZMod 3) = 0 - 1
      decide
    · change (-1 : ZMod s) = -((threeDigit 1 : ℤ) : ZMod s)
      rw [show threeDigit 1 = 1 by decide]
      simp
  have h := (generated (three.lists (s:=s)) univ).nsmul_mem inG (3*(s/2))
  rw [Prod.smul_mk,Nat.mul_comm 3,mul_smul,show (3:ℕ) • (-1:ZMod 3) = 0 by decide,
    nsmul_zero,show s/2*3=s+s/2 by have := even_iff_two_dvd.mp he;omega,
    add_smul,show s • (-1:ZMod s) = 0 by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul],
    zero_add,nsmul_eq_mul,mul_neg,mul_one] at h
  exact h

end Primrose.SignedPart.Lift
