module

public import Positive
public import SignedPresentation

@[expose] public section

/-! Fractional and signed parts of Lemma 5. No extra slack or restriction
    to balanced deletions. The real incidence-span claim is proved separately. -/
namespace Primrose
open Ten Finset
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V] {a : I → V} {S : I → Finset V} {T : Finset I}
  {y z : I → V} {R : I → V → V → Prop} {u : ℕ}

open Slack in
theorem retained_positive {B : Finset I} {flag : Bool}
    (hm : Fintype.card I = Fintype.card V)
    (hh : B.card ≤ 1) (he : flag = false → B.card=0)
    (ha : ∀ i ∉ B, ∀ j ∉ B, a i=a j → i=j)
    (h0 : ∀ i, 0 ∈ S i) (hleg : legal a S T y z)
    (hu : Damage.budget R u)
    (size : Enough (Fintype.card V - T.card) (T.card+u) T.card flag) :
    Damage.positive a S T y z R := by
  let n := Fintype.card V - T.card
  have hx : (univ \ T).card = n := by rw [card_univ_sdiff,hm]
  have hy : (univ \ T.image y).card = n := by
    rw [card_univ_sdiff,card_image_of_injOn hleg.1]
  have hz : (univ \ T.image z).card = n := by
    rw [card_univ_sdiff,card_image_of_injOn hleg.2.1]
  have ng : 0 < n := by unfold Enough at size; unfold n;omega
  have eq : Fintype.card V = n + T.card := by unfold n at *; omega
  have ctrl := controlled hx hy hz eq hh he ha hu size
  have inclusion : ∀ i j k, live a R i j k → member a S i j k ∧ ¬R i j k := by
    rintro i j k ⟨e,nr⟩
    exact ⟨by rw [member,offset,e,add_sub_cancel_right,sub_self];exact h0 i,nr⟩
  exact ctrl.weights hx hy hz ng inclusion

/-- Full fractional threshold, including m = 4r + 3u + 3. -/
theorem lemma5_positive (h0 : ∀ i, 0 ∈ S i) (e : I ≃ V) (b : I)
    (ha : ∀ i, i ≠ b → a i = e i) (hleg : legal a S T y z)
    (hu : Damage.budget R u) (hm : 4*T.card+3*u+3 ≤ Fintype.card V) :
    Damage.positive a S T y z R := by
  apply retained_positive (B:={b}) (flag:=true) (Fintype.card_congr e) (by simp)
    (by simp) _ h0 hleg hu (Or.inl (by omega))
  intro i hi j hj h
  rw [ha i (by simpa using hi),ha j (by simpa using hj)] at h
  exact e.injective h

/-- For zero additional damage this closes the one-unit gap. -/
theorem positive_through_sharp (e : I ≃ V) (b : I)
    (ha : ∀ i, i ≠ b → a i = e i) (h0 : ∀ i, 0 ∈ S i)
    (k : ℕ) (hm : 4*k+3 ≤ Fintype.card V) : positiveThrough a S k := by
  intro T h y z legal
  exact Damage.zero_positive a S T y z (lemma5_positive h0 e b ha legal
    Damage.zero_budget (by omega))

theorem lemma5_margins (h0 : ∀ i, 0 ∈ S i) (e : I ≃ V) (b : I)
    (ha : ∀ i, i ≠ b → a i = e i) (hleg : legal a S T y z)
    (hu : Damage.budget R u) (hm : 4*T.card+3*u+3 ≤ Fintype.card V)
    (hm' : 4*(T.card+u) < Fintype.card V) :
    Damage.positive a S T y z R ∧
    (Damage.signed a S T y z R ↔
      target a - (∑ i ∈ T, offset a i (y i) (z i)) ∈ generated S (univ \ T)) :=
  ⟨lemma5_positive h0 e b ha hleg hu hm, lemma5_signed h0 e b ha hleg hu hm hm'⟩

theorem positive_pure (h0 : ∀ i, 0 ∈ S i) (e : I ≃ V) (b : I)
    (ha : ∀ i, i ≠ b → a i = e i)
    (hu : Damage.budget R u) (hpos : 1 ≤ u) (hm : 3*u+2 ≤ Fintype.card V) :
    Damage.positive a S ∅ y z R := by
  apply retained_positive (B:={b}) (flag:=true) (Fintype.card_congr e) (by simp)
    (by simp) _ h0 (by simp [legal]) hu (Or.inr (Or.inl ⟨rfl,by simp;omega,by simp;omega⟩))
  intro i hi j hj h
  rw [ha i (by simpa using hi),ha j (by simpa using hj)] at h
  exact e.injective h

theorem positive_bijective (h0 : ∀ i, 0 ∈ S i) (e : I ≃ V)
    (hu : Damage.budget R u) (hm : 3*u < Fintype.card V) :
    Damage.positive e S ∅ y z R :=
  retained_positive (B:=∅) (flag:=false) (Fintype.card_congr e) (by simp)
    (by simp) (fun _ _ _ _ h => e.injective h) h0 (by simp [legal]) hu
    (Or.inr (Or.inr ⟨rfl,rfl,by simpa [Nat.succ_le_iff]⟩))

end Primrose
