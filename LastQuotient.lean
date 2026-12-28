module

public import LastFour

@[expose] public section

/-! Removing the one extra edge between intact twin rows leaves the same
presentation. The new column at the twin is already an old one. -/
namespace Primrose.SignedPart.Lift
open Pattern Finset Ten

variable {s : ℕ} [NeZero s]

theorem relation_inclusion {V : Type} [AddCommGroup V] [DecidableEq V]
    {E F : V → V → V → Prop} (h : ∀ i j k, E i j k → F i j k) :
    emptyRelations E ≤ emptyRelations F := by
  apply (AddSubgroup.closure_le _).mpr
  intro m hm
  apply AddSubgroup.subset_closure
  change Relation ∅ (fun _ => 0) (fun _ => 0) E m at hm
  cases hm with
  | erasedRow he => exact (notMem_empty _ he).elim
  | erasedCol he => simp at he
  | erasedSym he => simp at he
  | edge he => exact Relation.edge (h _ _ _ he)

theorem twin_relation {V : Type} [AddCommGroup V] [DecidableEq V]
    {E : V → V → V → Prop} {i t x y j k : V}
    (i₀ : E i x y) (t₀ : E t x y) (t₁ : E t j k) :
    rowG i + colG j - symG k ∈ emptyRelations E := by
  let N := emptyRelations E
  have edge {a b c} (ok : E a b c) : rowG a + colG b - symG c ∈ N :=
    AddSubgroup.subset_closure (k:= {u | Relation ∅ (fun _ => 0) (fun _ => 0) E u})
      (Relation.edge ok)
  have he := N.add_mem (N.sub_mem (edge i₀) (edge t₀)) (edge t₁)
  convert he using 1
  abel

def L4 (s : ℕ) [NeZero s] :=
  Live (four.base (s:=s) change4) four.lists ∅ (fun _ => 0) (fun _ => 0) (lastR s)
def U4 (s : ℕ) [NeZero s] :=
  Live (four.base (s:=s) change4) four.lists ∅ (fun _ => 0) (fun _ => 0) (four.deleted change4)

theorem last_rel (s : ℕ) [NeZero s] (hs : 5 ≤ s) : emptyRelations (L4 s) = emptyRelations (U4 s) := by
  have ne : (1:ZMod s) ≠ 0 := by
    intro he
    have h := ZMod.val_natCast_of_lt (show 1<s by omega)
    simp [he] at h
  have ok (i : ZMod 4) (hi : i=0 ∨ i=2) (j : ZMod 4) (hn : i ≠ 0 ∨ j ≠ 0) :
      L4 s (i,1) (j,0) (j+2,1) := by
    have hx : four.b i = 2 := by rcases hi with rfl|rfl <;> decide
    have kg : change4 ((i,1) : Four s) = 1 := by
      have nn : ((i,1) : Four s) ≠ 0 := fun e => ne (congrArg Prod.snd e)
      simp [change4,nn]
    have ok : ¬four.forbidden i j := by
      have t : ∀ i j, i=0 ∨ i=2 → ¬bad4 i j := by unfold bad4;decide +kernel
      exact t i j hi
    refine ⟨notMem_empty _,by simp,by simp,?_,?_⟩
    · have he : ((j+2,1) : Four s) = (j,0) + four.base change4 (i,1) := by
        simp [base,hx,kg]
      rw [he,offset,add_sub_cancel_left,sub_self]
      exact mem_insert_self _ _
    · rintro (h|⟨a,b,_⟩)
      · exact ok h.1
      · exact hn.elim (fun h => h (congrArg Prod.fst a)) (fun h => h (congrArg Prod.fst b))
  apply le_antisymm
  · apply relation_inclusion
    rintro x y z ⟨a,b,c,d,h⟩
    exact ⟨a,b,c,d,fun v => h (Or.inl v)⟩
  apply (AddSubgroup.closure_le _).mpr
  intro m hm
  change Relation ∅ (fun _ => 0) (fun _ => 0) (U4 s) m at hm
  cases hm with
  | erasedRow hh => exact (notMem_empty _ hh).elim
  | erasedCol hh => simp at hh
  | erasedSym hh => simp at hh
  | @edge i j k he =>
    by_cases ex : i=(0,1) ∧ j=(0,0) ∧ k=(2,1)
    · obtain ⟨rfl,rfl,rfl⟩ := ex
      exact twin_relation (ok 0 (Or.inl rfl) 1 (by decide)) (ok 2 (Or.inr rfl) 1 (by decide))
        (by simpa using ok 2 (Or.inr rfl) 0 (by decide))
    · obtain ⟨a,b,c,d,v⟩ := he
      apply AddSubgroup.subset_closure
      exact Relation.edge (show L4 s i j k from ⟨a,b,c,d,fun e => e.elim v ex⟩)

theorem last_quotient (hs : 5 ≤ s) :
    Nonempty (whole (four.base change4) four.lists (lastR s) ≃+ ℤ × ℤ × ZMod s) := by
  obtain ⟨e⟩ := actual_four s
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq (last_rel s hs)).trans e⟩

theorem last_wrong (hs : 5 ≤ s) :
    ¬ Nonempty (whole (four.base change4) four.lists (lastR s) ≃+
      ℤ × ℤ × (Four s ⧸ generated four.lists univ)) := by
  rintro ⟨e⟩
  exact excludes_full_four hs
    ⟨(QuotientAddGroup.quotientAddEquivOfEq (last_rel s hs).symm).trans e⟩

end Primrose.SignedPart.Lift
