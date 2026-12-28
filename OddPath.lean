module

public import QuotientThreshold

@[expose] public section

/-! The degree-two obstruction at arbitrary odd side in Section 8.
The parity of (x−1).val is the two-colouring of the path obtained by
deleting the two arcs across the cut {0,1}. -/
namespace Primrose.SignedPart.Path
open Finset Ten

variable {m : ℕ} [NeZero m]
def base (i : ZMod m) := if i=0 then (1 : ZMod m) else 0
def choices (i : ZMod m) : Finset (ZMod m) :=
  if i=0 then {0,-(1+1)} else {0}
def cut (i j k : ZMod m) := i=0 ∧ ((j=0 ∧ k=1) ∨ (j=1 ∧ k=0))
def arc (j k : ZMod m) := (j ≠ 0 ∧ k=j+1) ∨ (k ≠ 0 ∧ j=k+1)
def shade (x : ZMod m) : ZMod 2 := (x-1).val

omit [NeZero m] in
theorem two_nonzero (hm : 3 ≤ m) : (1:ZMod m)+1 ≠ 0 := by
  intro h
  have h' : ((2:ℕ) : ZMod m) = 0 := by rw [Nat.cast_ofNat,← one_add_one_eq_two];exact h
  have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 m).mp h')
  omega

omit [NeZero m] in
theorem shape (hm : 3 ≤ m) {i j k : ZMod m} :
    survives base choices cut i j k ↔
      (i=0 ∧ arc j k) ∨ (i≠0 ∧ k=j) := by
  by_cases h : i=0
  · have plus : k-j-1=0 ↔ k=j+1 := by rw [sub_eq_zero,sub_eq_iff_eq_add,add_comm]
    have minus : k-j-1= -(1+1) ↔ j=k+1 := by
      rw [sub_eq_iff_eq_add,show -(1+1) + 1 = (-1:ZMod m) by abel,
        sub_eq_iff_eq_add]
      exact ⟨fun hk => by rw [hk];abel,fun hj => by rw [hj];abel⟩
    simp only [survives, member, offset, choices, base, h, ite_true, mem_insert,
      mem_singleton,cut,plus,minus,arc]
    constructor
    · rintro ⟨(he|he),no⟩
      · exact Or.inl ⟨trivial,Or.inl ⟨fun hj => no ⟨trivial,Or.inl ⟨hj,by rw [he,hj,zero_add]⟩⟩,he⟩⟩
      · exact Or.inl ⟨trivial,Or.inr ⟨fun hk => no ⟨trivial,Or.inr ⟨by rw [he,hk,zero_add],hk⟩⟩,he⟩⟩
    · rintro (⟨_,(⟨hn,he⟩|⟨hn,he⟩)⟩|⟨ha,_⟩)
      · refine ⟨Or.inl he,?_⟩
        rintro ⟨_,(⟨e,_⟩|⟨e,ek⟩)⟩
        · exact hn e
        · rw [e] at he
          exact two_nonzero hm (he.symm.trans ek)
      · refine ⟨Or.inr he,?_⟩
        rintro ⟨_,(⟨hj,e⟩|⟨_,ek⟩)⟩
        · rw [e] at he
          exact two_nonzero hm (he.symm.trans hj)
        · exact hn ek
      · exact (ha rfl).elim
  · simp [survives, member, offset, choices, base, h,cut,sub_eq_zero]

theorem shade_step (hm : 3 ≤ m) (j : ZMod m) (hn : j ≠ 0) : 1 + shade j = shade (j+1) := by
  have : Fact (1<m) := ⟨by omega⟩
  have pos : j.val ≠ 0 := fun h => hn ((ZMod.val_eq_zero _).mp h)
  unfold shade
  rw [add_sub_cancel_right,ZMod.val_sub (by rw [ZMod.val_one];omega),ZMod.val_one,
      Nat.cast_pred (by omega)]
  abel

theorem unit_fails (hm : 3 ≤ m) :
    ¬unit (V:=ZMod m) base choices cut := by
  apply obstruction (fun i => if i=0 then (1:ZMod 2) else 0) shade shade
  · intro i j k he
    change (if i=0 then 1 else 0) + shade j = shade k
    rcases (shape hm).mp he with ⟨rfl,⟨hn,hk⟩|⟨hn,hj⟩⟩|⟨ne,rfl⟩
    · rw [ite_eq_left rfl,hk]; exact shade_step hm _ hn
    · rw [ite_eq_left rfl,hj,← shade_step hm _ hn,← add_assoc,ZModModule.add_self,zero_add]
    · rw [ite_eq_right ne,zero_add]
  · simp

theorem charge (m : ℕ) [NeZero m] (odd : Odd m) :
    target base ∈ generated (choices (m:=m)) univ := by
  have hu : (-(1+1):ZMod m) ∈ generated choices univ := by
    apply AddSubgroup.subset_closure (k := {v | ∃ i ∈ univ, v ∈ choices i})
    exact ⟨0,mem_univ _,by simp [choices]⟩
  have ht : target (base (m:=m)) = -1 := by simp [target,base]
  rw [ht]
  have e : m/2*2+1=m := by have := Nat.odd_iff.mp odd;omega
  have h' := congrArg (fun n : ℕ => (n:ZMod m)) e
  simp only [Nat.cast_add,Nat.cast_one, Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self] at h'
  have hh : (m/2) • (-(1+1):ZMod m) = 1 := by
    rw [nsmul_eq_mul,mul_neg,one_add_one_eq_two]
    exact neg_eq_of_add_eq_zero_left ((add_comm _ _).trans h')
  exact (generated choices univ).neg_mem (hh ▸ (generated choices univ).nsmul_mem hu (m/2))

end Primrose.SignedPart.Path
