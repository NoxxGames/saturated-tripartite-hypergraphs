module

public import DamagedSigned

@[expose] public section

/-! Integral presentation. Keep names of removed vertices in the free group
but kill their generators. Each retained oriented column is X_i + Y_b - Z_c. -/
namespace Primrose.SignedPart
open Ten Finset

variable {I V W : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
variable {T : Finset I} {y z : I → V} {E : I → V → V → Prop}

inductive Relation (T : Finset I) (y z : I → V) (E : I → V → V → Prop) :
    Margins I V → Prop where
  | erasedRow {i} : i ∈ T → Relation T y z E (rowG i)
  | erasedCol {b} : b ∈ T.image y → Relation T y z E (colG b)
  | erasedSym {c} : c ∈ T.image z → Relation T y z E (symG c)
  | edge {i b c} : E i b c → Relation T y z E (rowG i + colG b - symG c)

def relations (T : Finset I) (y z : I → V) (E : I → V → V → Prop) :
    AddSubgroup (Margins I V) := AddSubgroup.closure {x | Relation T y z E x}

abbrev Presentation (T : Finset I) (y z : I → V) (E : I → V → V → Prop) :=
  Margins I V ⧸ relations T y z E

/-- Images of all named basis vectors determine a homomorphism on integer margins. -/
theorem expand (m : Margins I V) :
    m = (∑ i, m.1 i • (rowG i : Margins I V)) +
        (∑ j, m.2.1 j • (colG j : Margins I V)) +
        (∑ k, m.2.2 k • (symG k : Margins I V)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i <;>
    simp [rowG,colG,symG,Prod.fst_sum,Prod.snd_sum,Pi.single_apply,mul_ite]

variable [AddCommGroup W]

theorem same_hom {f g : Margins I V →+ W}
    (hr : ∀ i, f (rowG i) = g (rowG i))
    (hc : ∀ j, f (colG j) = g (colG j))
    (hs : ∀ k, f (symG k) = g (symG k)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  rw [expand x]
  simp only [map_add,map_sum,map_zsmul,hr,hc,hs]

def evaluate (f : I → W) (g h : V → W) : Margins I V →+ W :=
  AddMonoidHom.mk' (fun x =>
    (∑ i, x.1 i • f i) + (∑ j, x.2.1 j • g j) + (∑ k, x.2.2 k • h k))
    (by intro x y; simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,sum_add_distrib];abel)

omit [DecidableEq V] in
@[simp] theorem evaluate_row (f : I → W) (g h : V → W) (i : I) :
    evaluate f g h (rowG i) = f i := by
  simp [evaluate,rowG,Pi.single_apply,ite_smul]

omit [DecidableEq I] in
@[simp] theorem evaluate_col (f : I → W) (g h : V → W) (j : V) :
    evaluate f g h (colG j) = g j := by
  simp [evaluate,colG,Pi.single_apply,ite_smul]

omit [DecidableEq I] in
@[simp] theorem evaluate_sym (f : I → W) (g h : V → W) (k : V) :
    evaluate f g h (symG k) = h k := by
  simp [evaluate,symG,Pi.single_apply,ite_smul]

omit [Fintype I] [Fintype V] in
theorem relations_le {D : Margins I V →+ W}
    (h₁ : ∀ i ∈ T, D (rowG i) = 0)
    (h₂ : ∀ b ∈ T.image y, D (colG b) = 0)
    (h₃ : ∀ c ∈ T.image z, D (symG c) = 0)
    (he : Laws E (fun i => D (rowG i)) (fun j => D (colG j)) (fun k => D (symG k))) :
    relations T y z E ≤ D.ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  change Relation T y z E x at hx
  apply AddMonoidHom.mem_ker.mpr
  cases hx with
  | erasedRow h => exact h₁ _ h
  | erasedCol h => exact h₂ _ h
  | erasedSym h => exact h₃ _ h
  | edge h => rw [map_sub,map_add,he _ _ _ h,sub_self]

omit [Fintype I] [Fintype V] in
theorem imposed {x : Margins I V} (hr : Relation T y z E x) :
    QuotientAddGroup.mk' (relations T y z E) x = 0 := by
  exact (QuotientAddGroup.eq_zero_iff x).mpr
    (AddSubgroup.subset_closure (k := {x | Relation T y z E x}) hr)

omit [Fintype I] [Fintype V] in
theorem imposed_laws (T : Finset I) (y z : I → V) (E : I → V → V → Prop) :
    let Q := QuotientAddGroup.mk' (relations T y z E)
    Laws E (fun i => Q (rowG i)) (fun b => Q (colG b)) (fun c => Q (symG c)) := by
  intro Q i b c h
  have e : Q (rowG i + colG b - symG c) = 0 := imposed (.edge h)
  rwa [map_sub,map_add,sub_eq_zero] at e

end Primrose.SignedPart
