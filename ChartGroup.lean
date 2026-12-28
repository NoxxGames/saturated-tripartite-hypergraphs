module

public import ChartPeriod

@[expose] public section

/-! The full arbitrary chart, including rowwise damage below one row's width. -/
namespace Primrose.SignedPart.Chart
open Ten Finset

variable {I V W : Type} [Fintype I] [AddCommGroup V] [AddCommGroup W]
  {a : I → V} {S : I → Finset V} {R : I → V → V → Prop} {i : I}

abbrev Target (a : I → V) (S : I → Finset V) (i : I) :=
  ℤ × (cosets a S i → ℤ) × torsion a S i

open Classical in
noncomputable def mark (a : I → V) (S : I → Finset V) (i : I) (v : V) : Target a S i :=
  (0,Pi.single (index a S i v) 1,π a S i (residue a S i v))

noncomputable def label (a : I → V) (S : I → Finset V) (i j : I) : Target a S i :=
  (1,0,π a S i (rowLabel a S i j))

theorem label_self (a : I → V) (S : I → Finset V) (i : I) :
    label a S i i = (1,0,0) := by
  have e : rowLabel a S i i = 0 := Subtype.ext (sub_self _)
  rw [label,e,map_zero]

theorem coordinate_law (a : I → V) (S : I → Finset V) (i : I) :
    Laws (member a S) (label a S i) (mark a S i)
        (fun v => (1,0,0) + mark a S i (v-a i)) := by
  intro j x y he
  obtain ⟨e,t⟩ := allowed i he
  simp only [label,mark,Prod.mk_add_mk,zero_add,add_zero,e,t]

variable [Fintype V]

noncomputable def projectAll (a : I → V) (S : I → Finset V) (i : I) :
    Margins I V →+ Target a S i :=
  evaluate (label a S i) (mark a S i) (fun v => (1,0,0) + mark a S i (v-a i))

open Classical in
noncomputable def unpack (p : W) (q : cosets a S i → W) (D : torsion a S i →+ W) :
    Target a S i →+ W :=
  AddMonoidHom.mk' (fun x => x.1 • p + (∑ j, x.2.1 j • q j) + D x.2.2) (by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,sum_add_distrib,map_add]
    abel)

theorem unpack_mark (p : W) (q : cosets a S i → W) (D : torsion a S i →+ W) (v : V) :
    unpack p q D (mark a S i v) = q (index a S i v) + D (π a S i (residue a S i v)) := by
  classical
  simp [mark,unpack,Pi.single_apply,ite_smul]

variable [DecidableEq I] [DecidableEq V]

theorem onto (a : I → V) (S : I → Finset V) (i : I) :
    Function.Surjective (projectAll a S i) := by
  classical
  let K' := (projectAll a S i).range
  have r : ((1,0,0) : Target a S i) ∈ K' :=
    ⟨rowG i, by rw [projectAll,evaluate_row,label_self]⟩
  have c (v : V) : mark a S i v ∈ K' := ⟨colG v,by rw [projectAll,evaluate_col]⟩
  have one (b : cosets a S i) :
      ((0,Pi.single b 1,0) : Target a S i) ∈ K' := by
    have he : residue a S i (origin a S i b) = 0 := by
      apply Subtype.ext
      change origin a S i b - origin a S i (index a S i (origin a S i b)) = 0
      rw [origin_ok,sub_self]
    simpa only [mark,he,origin_ok,map_zero] using c (origin a S i b)
  have rest (t : torsion a S i) :
      ((0,0,t) : Target a S i) ∈ K' := by
    obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective (within a S i) t
    let x := d.val + origin a S i 0
    have e : index a S i x = 0 := by
      have hd : index a S i d.val = 0 := (QuotientAddGroup.eq_zero_iff _).mpr d.property
      unfold x
      rw [map_add,origin_ok,hd,add_zero]
    have he : residue a S i x = d := by
      apply Subtype.ext
      change x - origin a S i (index a S i x) = d.val
      rw [e]
      exact add_sub_cancel_right _ _
    have hh : ((0,Pi.single 0 1,π a S i d) : Target a S i) ∈ K' := by
      simpa only [mark,e,he] using c x
    change ((0,0,π a S i d) : Target a S i) ∈ K'
    simpa only [Prod.mk_sub_mk,sub_zero,sub_self] using K'.sub_mem hh (one 0)
  have linear (v : cosets a S i → ℤ) : ((0,v,0) : Target a S i) ∈ K' := by
    have h : (∑ j, v j • ((0,Pi.single j 1,0) : Target a S i)) ∈ K' :=
      K'.sum_mem (fun j _ => K'.zsmul_mem (one j) (v j))
    have e : ∑ j, v j • ((0,Pi.single j 1,0) : Target a S i) = (0,v,0) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [Prod.fst_sum]
      · funext j
        simp [Prod.fst_sum,Prod.snd_sum,Pi.single_apply, mul_ite, Finset.sum_apply]
      · simp [Prod.snd_sum]
    rwa [e] at h
  rintro ⟨b,v,d⟩
  apply AddMonoidHom.mem_range.mp
  change (b,v,d) ∈ K'
  simpa using K'.add_mem (K'.add_mem (K'.zsmul_mem r b) (linear v)) (rest d)

theorem exact_rel (hz : ∀ j, 0 ∈ S j) (i : I) {u : ℕ}
    (hu : RowCap R u) {j : I} (wide : u < (S j).card) :
    relations ∅ (fun _ => 0) (fun _ => 0) (survives a S R) = (projectAll a S i).ker := by
  let E := survives a S R
  let Q := QuotientAddGroup.mk' (relations ∅ (fun _ => 0) (fun _ => 0) E)
  apply le_antisymm
  · apply relations_le
    · simp
    · simp
    · simp
    intro x y z he
    simpa only [projectAll,evaluate_row,evaluate_col,evaluate_sym] using
      coordinate_law a S i x y z he.1
  have la := restore_all hu wide (imposed_laws ∅ (fun _ => 0) (fun _ => 0) E)
  obtain ⟨p,q,D,hr,hc,hs⟩ := forms hz la i
  have eq : Q = (unpack p q D).comp (projectAll a S i) := by
    refine same_hom ?_ ?_ ?_
    · intro x
      simpa [Q,projectAll,label,unpack] using hr x
    · intro v
      simpa only [Q,AddMonoidHom.comp_apply,projectAll,evaluate_col,unpack_mark]
        using hc v
    · intro v
      rw [AddMonoidHom.comp_apply,projectAll,evaluate_sym,map_add,unpack_mark]
      have e : unpack p q D (1,0,0) = p := by simp [unpack]
      rw [e,← hc (v-a i)]
      exact hs v
  intro m hm
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change Q m = 0
  rw [eq,AddMonoidHom.comp_apply, AddMonoidHom.mem_ker.mp hm,map_zero]

theorem whole_equiv (hz : ∀ j, 0 ∈ S j) (i : I) {u : ℕ}
    (hu : RowCap R u) {j : I} (wide : u < (S j).card) :
    Nonempty (whole a S R ≃+ Target a S i) := by
  have heq : Live a S ∅ (fun _ => 0) (fun _ => 0) R = survives a S R := by
    funext x y z
    simp [Live,survives,member]
  unfold whole Presentation
  rw [heq]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq (exact_rel (a:=a) hz i hu wide)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (onto _ _ _))⟩

end Primrose.SignedPart.Chart
