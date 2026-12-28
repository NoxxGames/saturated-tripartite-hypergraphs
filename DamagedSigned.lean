module

public import SignedRows

@[expose] public section

/-! The actual signed incidence problem with arbitrary physical edge deletions. -/
namespace Primrose
open Finset Ten

namespace SignedPart

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

/-- Integer lattice of the given set E of triples, with unused coordinates zero. -/
def lattice (E : I → V → V → Prop) : AddSubgroup (Margins I V) where
  carrier := {m | ∃ w : Weights I V, (∀ i j k, w i j k ≠ 0 → E i j k) ∧ marginal w = m}
  zero_mem' := by
    exact ⟨0,by simp,by simp [marginal]; exact ⟨rfl,rfl⟩⟩
  add_mem' := by
    rintro x y ⟨w,hw,rfl⟩ ⟨v,hv,rfl⟩
    refine ⟨w+v,?_,?_⟩
    · intro i j k ne
      by_contra h
      exact ne (by simp [not_not.mp (mt (hw i j k) h),not_not.mp (mt (hv i j k) h)])
    · simp only [marginal,Pi.add_apply,sum_add_distrib,Prod.mk_add_mk,Pi.add_def]
  neg_mem' := by
    rintro m ⟨w,hw,rfl⟩
    refine ⟨-w,fun i j k h => hw _ _ _ (by simpa using h),?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i <;> simp [marginal,sum_neg_distrib]

variable {E : I → V → V → Prop}

theorem col_mem {i : I} {u v : V} (h : E i u v) :
    rowG i + colG u + symG v ∈ lattice E := by
  refine ⟨δ i u v,?_,marginal_delta _ _ _⟩
  intro j b c hn
  by_cases h₁ : j = i
  · by_cases h₂ : b = u
    · by_cases h₃ : c = v
      · rwa [h₁,h₂,h₃]
      · exact (hn (by simp [δ,h₃])).elim
    · exact (hn (by simp [δ,h₂])).elim
  · exact (hn (by simp [δ,h₁])).elim

abbrev Presented (E : I → V → V → Prop) :=
  Margins I V ⧸ lattice E

noncomputable def project (E : I → V → V → Prop) : Margins I V →+ Presented E :=
  QuotientAddGroup.mk' (lattice E)

theorem project_laws (E : I → V → V → Prop) :
    Laws E (fun i => project E (rowG i)) (fun b => project E (colG b))
      (fun c => -project E (symG c)) := by
  intro i b c he
  have h : project E (rowG i + colG b + symG c) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (col_mem he)
  rw [map_add,map_add] at h
  exact eq_neg_of_add_eq_zero_left h

variable [AddCommGroup V] {a : I → V} {S : I → Finset V} {T : Finset I}
  {y z : I → V} {R : I → V → V → Prop} {u : ℕ}

theorem signed_iff_lattice :
    Damage.signed a S T y z R ↔ demand T y z ∈ lattice (Live a S T y z R) := by
  constructor
  · rintro ⟨w, hw, h₁, h₂, h₃⟩
    exact ⟨w,hw,Prod.ext (funext h₁) (Prod.ext (funext h₂) (funext h₃))⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨w,hw,congrFun (congrArg Prod.fst h),congrFun (congrArg (fun x => x.2.1) h),
      congrFun (congrArg (fun x => x.2.2) h)⟩

/-- Test all potentials by using the universal one in the actual quotient. -/
theorem signed_of_potentials
    (kill : ∀ {W : Type} [AddCommGroup W] (f : I → W) (g h : V → W),
      Laws (Live a S T y z R) f g h →
      (∑ i ∈ univ \ T, f i) + (∑ b ∈ univ \ T.image y, g b) -
        (∑ c ∈ univ \ T.image z, h c) = 0) :
    Damage.signed a S T y z R := by
  let E := Live a S T y z R
  have h := kill _ _ _ (project_laws E)
  apply signed_iff_lattice.mpr
  apply (QuotientAddGroup.eq_zero_iff (N := lattice E) _).mp
  change project E (demand T y z) = 0
  rw [demand_columns,map_add,map_add,map_sum,map_sum,map_sum]
  simpa only [sum_neg_distrib,sub_neg_eq_add] using h

theorem regular_signed (card : Fintype.card I = Fintype.card V)
    (hleg : legal a S T y z) (reg : Regular a S T y z R) :
    Damage.signed a S T y z R ↔
      target a - (∑ i ∈ T, offset a i (y i) (z i)) ∈ generated S (univ \ T) := by
  constructor
  · rintro ⟨w, hw, hr, hb, hc⟩
    refine signed_charge hleg ⟨w, ?_, hr,hb,hc⟩
    intro i b c hn
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hw i b c hn
    exact ⟨h₁,h₂,h₃,h₄⟩
  · intro hcharge
    apply signed_of_potentials
    intro W inst f g h L
    exact kills_unit reg card hleg hcharge L

end SignedPart

open SignedPart
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V] {a : I → V} {S : I → Finset V} {T : Finset I}
  {y z : I → V} {R : I → V → V → Prop} {u : ℕ}

/-- The signed equivalence of Lemma 5 at the manuscript's two inequalities.
R may remove a different collection of triples at every coordinate. -/
theorem lemma5_signed (h0 : ∀ i, 0 ∈ S i) (e : I ≃ V) (b : I)
    (ha : ∀ i, i ≠ b → a i = e i) (hleg : legal a S T y z)
    (hu : Damage.budget R u) (hm : 4*T.card+3*u+3 ≤ Fintype.card V)
    (hm' : 4*(T.card+u) < Fintype.card V) :
    Damage.signed a S T y z R ↔
      target a - (∑ i ∈ T, offset a i (y i) (z i)) ∈ generated S (univ \ T) :=
  regular_signed (Fintype.card_congr e) hleg (regular_of_near h0 e b ha hu hm hm')

end Primrose
