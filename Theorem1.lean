module

public import RowGame
public import DegreeOne
public import CyclicConstruction
public import ProductConstruction

@[expose] public section

/-! Theorem 1 and Proposition 7, with the two different edge-damage rules.
The actual triple sets are counted. Chosen physical vertices are never
silently replaced by their offsets in the statement. -/
namespace Primrose
open Finset Ten SignedPart
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V] {a : I → V} {S : I → Finset V} {k : ℕ}

/-- Both histories and damage sets are universally quantified. -/
def Resistant (a : I → V) (S : I → Finset V) (k : ℕ) : Prop :=
  physicalSaturated a S ∧ completePairs a S ∧ firstRejects a S (k+1) ∧
  positiveThrough a S k ∧ everySigned a S k ∧
  ∀ (T : Finset I), T.card ≤ k → ∀ y z, legal a S T y z →
    ∀ u (R : I → V → V → Prop), Damage.budget R u →
     ((4*T.card+3*u+3 ≤ Fintype.card V ∧ 4*(T.card+u) < Fintype.card V) ∨
      (T.card=0 ∧ 1 ≤ u ∧ 3*u+2 ≤ Fintype.card V ∧
        (4*u-1 ≤ Fintype.card V ∨ ∃ i, u < (S i).card))) →
     Damage.positive a S T y z R ∧ Damage.signed a S T y z R

omit [AddCommGroup V] in
theorem one_missing (e : I ≃ V) (b : I) (ha : ∀ i,i≠b → a i=e i) :
    Fintype.card V - (univ.image a).card ≤ 1 := by
  have sub : (univ.erase b).image e ⊆ univ.image a := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i,mem_univ _,ha i (mem_erase.mp hi).1⟩
  have t := card_le_card sub
  rw [card_image_of_injective _ e.injective,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_congr e] at t
  omega

theorem pure_unit (e : I ≃ V) (b : I) (ha : ∀ i,i≠b → a i=e i)
    (hz : ∀ i,0 ∈ S i) (hg : generated S univ = ⊤)
    {R : I → V → V → Prop} {u : ℕ} (hu : Damage.budget R u)
    (pos : 1 ≤ u) (hm : 3*u+2 ≤ Fintype.card V)
    (hb : 4*u-1 ≤ Fintype.card V ∨ ∃ i, u < (S i).card) :
    SignedPart.unit a S R := by
  have hq : target a ∈ generated S univ := by rw [hg]; trivial
  have c := Fintype.card_congr e
  rcases hb with floor|⟨i,wide⟩
  · by_cases u1 : u=1
    · subst u
      exact (corollary14 c hz (by omega) hu).mpr hq
    have few := one_missing e b ha
    exact (theorem13 c hz hu (by omega) floor (by omega)).2.2.mpr hq
  · exact (wide_row_unit c hz hu.1 wide).mpr hq

theorem transfer (e : I ≃ V) (b : I) (ha : ∀ i,i≠b → a i=e i)
    (h0 : ∀ i,0 ∈ S i) (sat : saturated S univ (target a)) (pair : completePairs a S)
    (hs : 4*k+3 ≤ Fintype.card V)
    (hg : ∀ T : Finset I, T.card ≤ k → generated S (univ \ T)=⊤)
    (no : ¬canA S (k+1) univ (target a)) : Resistant a S k := by
  have m := Fintype.card_congr e
  have pos := positive_through_sharp e b ha h0 k hs
  have sig : everySigned a S k := by
    intro n hn T ht y z leg
    apply (Damage.zero_signed _ _ _ _ _).mp
    apply (lemma5_signed h0 e b ha leg Damage.zero_budget (by omega) (by omega)).mpr
    rw [hg _ (by omega)]
    trivial
  refine ⟨(Displacement.actual_saturation m).mpr sat,pair,⟨?_,?_⟩,pos,sig,?_⟩
  · intro j hj
    exact from_history m sig pos (n:=j) (T:=∅) (by simp;omega) (by simp [legal])
  · intro ht
    have init : legal a S ∅ (fun _ => 0) (fun _ => 0) := by simp [legal]
    have h := rowA init (n:=k+1) (by rw [card_empty];omega) ht
    exact no (by simpa [charge] using h)
  · intro T ht y z leg u R hu allowed
    rcases allowed with ⟨lim,lim'⟩|⟨zT,hp,lim,width⟩
    · have h := lemma5_margins h0 e b ha leg hu lim lim'
      refine ⟨h.1,h.2.mpr ?_⟩
      rw [hg T ht];trivial
    · have hT := card_eq_zero.mp zT
      subst T
      refine ⟨positive_pure h0 e b ha hu hp lim,?_⟩
      have gen := hg ∅ ht
      rw [sdiff_empty] at gen
      have h := pure_unit e b ha h0 gen hu hp lim width
      simpa [SignedPart.unit,Damage.signed] using h

theorem transfer_special (e : I ≃ V) (b : I) (ha : ∀ i,i≠b → a i=e i)
    (h0 : ∀ i,0 ∈ S i) (sat : saturated S univ (target a)) (pair : completePairs a S)
    (hs : 4*k+3 ≤ Fintype.card V)
    (ct : (special S univ).card=k+1)
    (hg : ∀ i ∈ special S univ, AddSubgroup.closure (S i : Set V)=⊤) :
    Resistant a S k := by
  apply transfer e b ha h0 sat pair hs (full_of_few ct hg)
  rw [← ct]
  exact no_all_special (fun i _ => h0 i) sat.1

/-- Theorem 1 in v10. The integral bound with constant 14 and the floor
    square root implies the printed asymptotic and the explicit bound 32. -/
theorem theorem1 (m k : ℕ) [NeZero m] (hm : 11 ≤ m) (hk : 2 ≤ k)
    (range : k ≤ (m-3)/4) :
    ∃ (a : ZMod m → ZMod m) (S : ZMod m → Finset (ZMod m)),
      Resistant a S k ∧ (edges a S).card ≤ m^2 + 14*m*(Nat.sqrt m+k) := by
  obtain ⟨a,S,b,ha,h0,sat,pair,ct,gen,bound⟩ := cyclic_construction14 m k hm hk (by omega)
  refine ⟨a,S,transfer_special (Equiv.refl _) b ha h0 sat pair (by rw [ZMod.card];omega) ct gen,?_⟩
  rw [edges_card,ZMod.card]
  exact (Nat.mul_le_mul_left _ bound).trans (by apply le_of_eq;ring)

/-- Proposition 7 with the full edge count, quantifiers and endpoints. -/
theorem proposition7 (q d : ℕ) [NeZero q] (hq : 3 ≤ q) (hd : 2 ≤ d) :
    ∃ (a : (Fin d → ZMod q) → (Fin d → ZMod q))
      (S : (Fin d → ZMod q) → Finset (Fin d → ZMod q)),
      Resistant a S (d-1) ∧ firstRejects a S d ∧
      (edges a S).card = q^d*(q^d+(d^2*(q-1)-d)) := by
  obtain ⟨a,S,b,ha,h0,sat,pair,full,hno,he⟩ := product_construction q d hq hd
  have hx := ProductRows.room_pow hd hq
  have ord : Fintype.card (Fin d → ZMod q) = q^d := by simp [ZMod.card]
  have r := transfer (Equiv.refl _) b ha h0 sat pair
    (by rw [ord];omega : 4*(d-1)+3 ≤ Fintype.card (Fin d → ZMod q)) full
    (by rwa [Nat.sub_add_cancel (show 1 ≤ d by omega)])
  exact ⟨a,S,r,by simpa only [Nat.sub_add_cancel (show 1 ≤ d by omega)] using r.2.2.1,
    by rw [edges_card,ord,he]⟩

theorem first_gap_control :
    ∃ (a : ZMod 11 → ZMod 11) (S : ZMod 11 → Finset (ZMod 11)),
      Resistant a S 2 ∧ (edges a S).card = 220 := by
  obtain ⟨S,⟨hz,hs,h1,ht,hgen⟩,count⟩ := Cyclic.intervals (m:=11) (k:=2)
    (by decide) (by decide) (by decide)
  let a := Construction.change (-1 : ZMod 11)
  have hg : saturated S univ (target a) := by
    rw [show target a = _ from Construction.target_change _]
    exact hs
  exact ⟨a,S,transfer_special (Equiv.refl _) 0 (fun _ hi => Construction.outside _ hi)
    hz hg (Construction.complete _ hz (Cyclic.one_not_zero (by decide)) h1)
    (by rw [ZMod.card]) ht hgen,by rw [edges_card,ZMod.card,count]⟩

end Primrose
