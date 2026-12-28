module

public import PowerCertificate

@[expose] public section

/-! Two-scale signed obstructions. The coarse alphabet is arbitrary and
the second coordinate has arbitrary positive order s. -/
namespace Primrose.SignedPart.Lift
open Finset Ten

variable {A : Type} [AddCommGroup A] {s : ℕ} [NeZero s]

structure Pattern (A : Type) where
  b : A → A
  d : A
  F : A → ℤ
  C : A → ℤ
  D : A → ℤ
  forbidden : A → A → Prop
  W : A → A → A → ℕ
  mass : ℕ

namespace Pattern
variable (P : Pattern A)

abbrev Board (A : Type) (s : ℕ) := A × ZMod s

def base (κ : Board A s → ZMod s) (i : Board A s) : Board A s := (P.b i.1,κ i)
def extra (s : ℕ) [NeZero s] (i : A) : Board A s := (P.d-P.b i,-(P.F i : ZMod s))
def lists [DecidableEq A] (i : Board A s) : Finset (Board A s) := {0,P.extra s i.1}
def deleted (κ : Board A s → ZMod s) (i j k : Board A s) : Prop :=
  P.forbidden i.1 j.1 ∧ k = j + P.base κ i
def fibre (κ : Board A s → ZMod s) (i : Board A s) (j k : A) : ZMod s :=
  κ i + ((P.D k - P.C j - P.F i.1 : ℤ) : ZMod s)

variable [Fintype A] [DecidableEq A]

structure Valid (P : Pattern A) : Prop where
  row : ∀ i j l, P.forbidden i j → P.forbidden i l → j=l
  col : ∀ i j l, P.forbidden i j → P.forbidden l j → i=l
  sym : ∀ i j k l, P.forbidden i j → P.forbidden k l → j+P.b i=l+P.b k → i=k
  sep : ∀ i j, P.forbidden i j → P.b i ≠ P.d
  eqn : ∀ i j, ¬P.forbidden i j → P.D (j+P.b i) = P.C j + P.F i
  alt : ∀ j, P.D (j+P.d) = P.C j
  supp : ∀ i j k, 0 < P.W i j k ↔ ((k=j+P.b i ∧ ¬P.forbidden i j) ∨ k=j+P.d)
  pos : 0 < P.mass
  wrow : ∀ i, (∑ j, ∑ k, P.W i j k) = P.mass
  wcol : ∀ j, (∑ i, ∑ k, P.W i j k) = P.mass
  wsym : ∀ k, (∑ i, ∑ j, P.W i j k) = P.mass

variable {P} (ok : P.Valid) (κ : Board A s → ZMod s)

include ok

theorem support (i j k : Board A s) :
    survives (P.base κ) P.lists (P.deleted κ) i j k ↔
      0 < P.W i.1 j.1 k.1 ∧ k.2 = j.2 + P.fibre κ i j.1 k.1 := by
  have eq₁ : offset (P.base κ) i j k = 0 ↔ k=j+P.base κ i := by
    rw [offset,sub_eq_zero,sub_eq_iff_eq_add,add_comm]
  have eq₂ : offset (P.base κ) i j k = P.extra s i.1 ↔
      k.1=j.1+P.d ∧ k.2 = j.2+(κ i - (P.F i.1 : ZMod s)) := by
    rw [offset,sub_eq_iff_eq_add,sub_eq_iff_eq_add, Prod.ext_iff]
    simp only [Prod.fst_add, Prod.snd_add, extra,base,sub_add_cancel]
    constructor
    · rintro ⟨hc,hf⟩
      exact ⟨hc.trans (add_comm _ _),hf.trans (by abel)⟩
    · rintro ⟨hc,hf⟩
      exact ⟨hc.trans (add_comm _ _),hf.trans (by abel)⟩
  have n : k = j + P.base κ i ↔ k.1=j.1+P.b i.1 ∧ k.2=j.2+κ i :=
    Prod.ext_iff
  simp only [survives,member,lists,mem_insert,mem_singleton,eq₁,eq₂,deleted,n,ok.supp]
  constructor
  · rintro ⟨(⟨e₁,e₂⟩|⟨e₁,e₂⟩),hd⟩
    · have hg : ¬P.forbidden i.1 j.1 := fun h => hd ⟨h,e₁,e₂⟩
      refine ⟨Or.inl ⟨e₁,hg⟩,?_⟩
      rw [fibre,e₁,ok.eqn _ _ hg,add_sub_cancel_left,sub_self]
      simpa
    · refine ⟨Or.inr e₁,?_⟩
      rw [fibre,e₁,ok.alt,sub_self]
      simpa [sub_eq_add_neg] using e₂
  · rintro ⟨(⟨e₁,hg⟩|e₁),e₂⟩
    · refine ⟨Or.inl ⟨e₁,?_⟩,fun h => hg h.1⟩
      rw [fibre,e₁,ok.eqn _ _ hg,add_sub_cancel_left,sub_self] at e₂
      simpa using e₂
    · refine ⟨Or.inr ⟨e₁,?_⟩,?_⟩
      · rw [fibre,e₁,ok.alt,sub_self] at e₂
        simpa [sub_eq_add_neg] using e₂
      · intro h
        exact ok.sep _ _ h.1 (add_left_cancel (h.2.1.symm.trans e₁))

theorem positive :
    Damage.positive (P.base κ) P.lists ∅ (fun _ => 0) (fun _ => 0) (P.deleted κ) := by
  have sums := lift_totals (P.fibre κ) P.W P.mass ok.wrow ok.wcol ok.wsym
  apply positive_of_uniform (mul_pos (by exact_mod_cast Fintype.card_pos)
    (by exact_mod_cast ok.pos)) (coarseLift (P.fibre κ) P.W) _ sums.1 sums.2.1 sums.2.2
  intro i j k
  rw [support ok κ,coarseLift]
  by_cases he : k.2 = j.2 + P.fibre κ i j.1 k.1
  · rw [ite_eq_left he]
    constructor
    · exact fun h => by exact_mod_cast h.1
    · intro hh
      have hn : P.W i.1 j.1 k.1 = 0 := Nat.eq_zero_of_not_pos fun h => hh ⟨h,he⟩
      simp [hn]
  · simp [he]

theorem dual :
    Laws (survives (P.base κ) P.lists (P.deleted κ))
      (fun x => κ x - (P.F x.1 : ZMod s))
      (fun y => y.2 - (P.C y.1 : ZMod s))
      (fun z => z.2 - (P.D z.1 : ZMod s)) := by
  intro i j k h
  have he := ((support ok κ i j k).mp h).2
  dsimp only
  rw [he,fibre,Int.cast_sub,Int.cast_sub]
  abel

end Pattern
end Primrose.SignedPart.Lift
