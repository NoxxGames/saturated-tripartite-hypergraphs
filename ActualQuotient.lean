module

public import CoarseQuotient

@[expose] public section

/-! Identify the full chart quotient without assuming regularity of
the deleted neutral table. The stated output coordinates are retained. -/
namespace Primrose.SignedPart
open Ten Finset

variable {I V W : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
   [AddCommGroup W] {E : I → V → V → Prop}

abbrev emptyRelations (E : I → V → V → Prop) [Zero V] :=
  relations ∅ (fun _ => (0:V)) (fun _ => (0:V)) E

def direct (a : I → W) (c w : V → W) : Margins I V →+ ℤ × ℤ × W :=
  evaluate (fun i => (1,0,a i)) (fun j => (0,1,c j)) (fun k => (1,1,w k))

variable {a : I → W} {c w : V → W}

theorem direct_onto (u : Function.Surjective a) (v : Function.Surjective c) :
    Function.Surjective (direct a c w) := by
  let K := (direct a c w).range
  have rows (x : W) : (1,0,x) ∈ K := by
    obtain ⟨i,rfl⟩ := u x
    exact ⟨rowG i,by rw [direct,evaluate_row]⟩
  have cols (x : W) : (0,1,x) ∈ K := by
    obtain ⟨j,rfl⟩ := v x
    exact ⟨colG j,by rw [direct,evaluate_col]⟩
  rintro ⟨i,j,z⟩
  apply AddMonoidHom.mem_range.mp
  change (i,j,z) ∈ K
  have last : (0,0,z) ∈ K := by
    simpa only [Prod.mk_sub_mk,sub_zero,sub_self] using K.sub_mem (rows z) (rows 0)
  simpa using K.add_mem (K.add_mem (K.zsmul_mem (rows 0) i) (K.zsmul_mem (cols 0) j)) last

variable [Zero V]

theorem direct_exact (laws : Laws E a c w)
    (reg : ∀ {U : Type} [AddCommGroup U] (f : I → U) (g h : V → U), Laws E f g h →
      ∃ (D : W →+ U) (p q : U), (∀ i, f i = p + D (a i)) ∧
        (∀ j, g j = q + D (c j)) ∧ (∀ k, h k = p+q+D (w k))) :
    emptyRelations E = (direct a c w).ker := by
  let Q := QuotientAddGroup.mk' (emptyRelations E)
  apply le_antisymm
  · apply relations_le
    · simp
    · simp
    · simp
    intro i j k he
    simp only [direct,evaluate_row,evaluate_col,evaluate_sym, Prod.mk_add_mk,
      add_zero,zero_add,laws i j k he]
  · have rel : Laws E (fun i => Q (rowG i)) (fun j => Q (colG j)) (fun k => Q (symG k)) :=
      imposed_laws ∅ (fun _ => 0) (fun _ => 0) E
    obtain ⟨D,p,q,r,s,t⟩ := reg _ _ _ rel
    have eq : Q = (decoder p q D).comp (direct a c w) := by
      refine same_hom ?_ ?_ ?_
      · intro i
        simpa [direct,decoder] using r i
      · intro j
        simpa [direct,decoder] using s j
      · intro k
        simpa [direct,decoder] using t k
    intro m hm
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change Q m = 0
    rw [eq,AddMonoidHom.comp_apply,AddMonoidHom.mem_ker.mp hm,map_zero]

theorem direct_iso (eq : emptyRelations E = (direct a c w).ker)
    (u : Function.Surjective a) (v : Function.Surjective c) :
    Nonempty ((Margins I V ⧸ emptyRelations E) ≃+ ℤ × ℤ × W) :=
  ⟨(QuotientAddGroup.quotientAddEquivOfEq eq).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (direct_onto u v))⟩

namespace Lift.Pattern
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {s : ℕ} [NeZero s] {P : Pattern A} {κ : Board A s → ZMod s} {h : A → ℕ}

theorem quotient (conn : Connected P κ h) :
    Nonempty (whole (P.base κ) P.lists (P.deleted κ) ≃+ ℤ × ℤ × ZMod s) := by
  have eqn :
      Live (P.base κ) P.lists ∅ (fun _ => 0) (fun _ => 0) (P.deleted κ) =
      survives (P.base κ) P.lists (P.deleted κ) := by
    funext i j k
    simp [Live,survives,member]
  unfold whole
  rw [eqn]
  apply direct_iso (a := P.tag κ) (c := P.input) (w := P.output) _ conn.fibre
  · intro v
    exact ⟨(0,v),by simp [input,conn.base]⟩
  · refine direct_exact (dual conn.valid κ) ?_
    intro U inst f g h law
    exact affine conn law

end Lift.Pattern
end Primrose.SignedPart
