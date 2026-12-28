module

public import UnitLaw

@[expose] public section

/-! The arbitrary-baseline undamaged presentation in the row-transport
paragraph on p. 23. Use K/T in the form K modulo the inverse image of T. -/
namespace Primrose.SignedPart.Chart
open Ten Finset

variable {I V W : Type} [Fintype I] [AddCommGroup V] [AddCommGroup W]
  {a : I → V} {S : I → Finset V} {f : I → W} {g h : V → W} {i : I}

def K (a : I → V) (S : I → Finset V) (i : I) : AddSubgroup V :=
  generated S univ ⊔ AddSubgroup.closure (Set.range (fun j => a j - a i))

abbrev cosets (a : I → V) (S : I → Finset V) (i : I) := V ⧸ K a S i
abbrev within (a : I → V) (S : I → Finset V) (i : I) :=
  (generated S univ).comap (K a S i).subtype
abbrev torsion (a : I → V) (S : I → Finset V) (i : I) :=
  (K a S i) ⧸ within a S i

noncomputable def index (a : I → V) (S : I → Finset V) (i : I) : V →+ cosets a S i :=
  QuotientAddGroup.mk' (K a S i)
noncomputable def origin (a : I → V) (S : I → Finset V) (i : I) :
    cosets a S i → V :=
  Function.surjInv (QuotientAddGroup.mk'_surjective (K a S i))

theorem origin_ok (a : I → V) (S : I → Finset V) (i : I) (u : cosets a S i) :
    index a S i (origin a S i u) = u :=
  Function.surjInv_eq (QuotientAddGroup.mk'_surjective _) _

def rowLabel (a : I → V) (S : I → Finset V) (i j : I) : K a S i :=
  ⟨a j - a i,show a j - a i ∈ K a S i from
    (le_sup_right : AddSubgroup.closure (Set.range (fun j => a j - a i)) ≤ K a S i)
      (AddSubgroup.subset_closure (Set.mem_range_self j))⟩

noncomputable def residue (a : I → V) (S : I → Finset V) (i : I) (b : V) : K a S i :=
  ⟨b - origin a S i (index a S i b), (QuotientAddGroup.eq_iff_sub_mem (N := K a S i)).mp
    (origin_ok a S i _).symm⟩

noncomputable def π (a : I → V) (S : I → Finset V) (i : I) :
    K a S i →+ torsion a S i := QuotientAddGroup.mk' _

theorem allowed (i : I) {j : I} {b c : V} (he : member a S j b c) :
    index a S i (c-a i) = index a S i b ∧
      π a S i (residue a S i (c-a i)) = π a S i (rowLabel a S i j) + π a S i (residue a S i b) := by
  have off : c-b-a j ∈ generated S univ :=
    AddSubgroup.subset_closure (k:={x | ∃ j ∈ univ, x ∈ S j}) ⟨j,mem_univ _,he⟩
  have eq : index a S i (c-a i) = index a S i b := by
    apply (QuotientAddGroup.eq_iff_sub_mem (N := K a S i)).mpr
    rw [show c-a i-b=c-b-a j+(a j-a i) by abel]
    exact (K a S i).add_mem ((le_sup_left : generated S univ ≤ K a S i) off)
      (rowLabel a S i j).property
  refine ⟨eq,?_⟩
  rw [← map_add]
  apply (QuotientAddGroup.eq_iff_sub_mem (N:=within a S i)).mpr
  change (c-a i-origin a S i (index a S i (c-a i))) -
    (a j-a i+(b-origin a S i (index a S i b))) ∈ generated S univ
  rw [eq]
  convert off using 1
  abel

omit [Fintype I] in
theorem neutral (hz : ∀ j, 0 ∈ S j) (H : Laws (member a S) f g h) (j : I) (b : V) :
    f j + g b = h (b+a j) := by
  apply H
  simp [member,offset,hz j]

theorem periods_all (hz : ∀ j, 0 ∈ S j) (H : Laws (member a S) f g h) :
    generated S univ ≤ periods g := by
  apply (AddSubgroup.closure_le _).mpr
  rintro d ⟨j,_,hd⟩ x
  have ok : member a S j x (x+a j+d) := by
    rw [member,offset,show x+a j+d-x-a j=d by abel];exact hd
  apply add_left_cancel (a:=f j)
  rw [neutral hz H, H j _ _ ok, show x+d+a j=x+a j+d by abel]

omit [Fintype I] in
theorem inc (hz : ∀ j, 0 ∈ S j) (H : Laws (member a S) f g h) (i j : I) (x : V) :
    g (x+(a j-a i)) - g x = f j-f i := by
  have e := neutral hz H i (x+(a j-a i))
  rw [show x+(a j-a i)+a i=x+a j by abel,← neutral hz H] at e
  calc
    _ = f i + g (x+(a j-a i)) - f i - g x := by abel
    _ = _ := by rw [e];abel

theorem sub_constants (hz : ∀ j, 0 ∈ S j) (H : Laws (member a S) f g h) (i : I) :
    K a S i ≤ Pure.constants g := by
  refine sup_le ?_ ((AddSubgroup.closure_le _).mpr ?_)
  · intro d hd u v
    have t : ∀ z, g (z+d) = g z := periods_all hz H hd
    rw [Pure.step,Pure.step,t,t,sub_self,sub_self]
  · rintro _ ⟨j,rfl⟩ u v
    exact (inc hz H i j u).trans (inc hz H i j v).symm

theorem forms (hz : ∀ j, 0 ∈ S j) (H : Laws (member a S) f g h) (i : I) :
    ∃ (p : W) (q : cosets a S i → W) (D : torsion a S i →+ W),
      (∀ j, f j = p + D (π a S i (rowLabel a S i j))) ∧
      (∀ x, g x = q (index a S i x) + D (π a S i (residue a S i x))) ∧
      (∀ y, h y = p + g (y-a i)) := by
  have shift (d : K a S i) (x : V) : g (x+d.val)-g x = g d.val - g 0 := by
    have he : Pure.flat g d.val := sub_constants hz H i d.property
    simpa only [Pure.step,zero_add] using he x 0
  let L : K a S i →+ W := AddMonoidHom.mk' (fun d => g d.val - g 0) (by
    intro x y
    change g (x.val + y.val) - g 0 = _
    rw [← shift y x.val];abel)
  have sub : within a S i ≤ L.ker := by
    intro x hx
    change g x.val - g 0 = 0
    have he : ∀ b, g (b+x.val) = g b := periods_all hz H hx
    rw [← zero_add x.val,he,sub_self]
  let D := QuotientAddGroup.lift _ L sub
  refine ⟨f i,fun j => g (origin a S i j), D,?_,?_,?_⟩
  · intro j
    change f j = f i + (g (a j-a i)-g 0)
    have he := inc hz H i j 0
    rw [zero_add] at he
    rw [he,add_sub_cancel]
  · intro x
    let d := residue a S i x
    let v := origin a S i (index a S i x)
    change g x = g v + (g d.val - g 0)
    rw [← shift d v,add_sub_cancel,show v+d.val=x by change v+(x-v)=x;abel]
  · intro y
    rw [neutral hz H,sub_add_cancel]

end Primrose.SignedPart.Chart
