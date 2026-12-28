module

public import FullRank

@[expose] public section

/-! Balanced real margins, in the actual labelled space. Rows, columns
and symbols are distinct copies. We work with vectors supported on the
survivors, extending by zero on removed vertices. -/
namespace Primrose.Slack
open Finset Balance
variable {I V : Type} [DecidableEq I] [DecidableEq V]
abbrev Plane (I V : Type) := Nodes I V → ℝ

def unitV (x : Nodes I V) : Plane I V := Pi.single x 1
def edgeVector (i : I) (j k : V) : Plane I V :=
  unitV (row i) + unitV (col j) + unitV (symb k)

def RealSpan (H : I → V → V → Prop) (X : Finset I) (Y Z : Finset V) : Prop :=
  ∀ (p : I → ℝ) (q w : V → ℝ),
    (∑ i ∈ X,p i) = (∑ j ∈ Y,q j) → (∑ i ∈ X,p i) = (∑ k ∈ Z,w k) →
     (∑ i ∈ X,p i • (unitV (row i) : Plane I V)) +
     (∑ j ∈ Y,q j • (unitV (col j) : Plane I V)) +
     (∑ k ∈ Z,w k • (unitV (symb k) : Plane I V)) ∈
     Submodule.span ℝ {e | ∃ i ∈ X, ∃ j ∈ Y, ∃ k ∈ Z, H i j k ∧ e=edgeVector i j k}

variable {X : Finset I} {Y Z : Finset V} {H : I → V → V → Prop} {n : ℕ}
  [Fintype I] [Fintype V] [Nonempty V] {l v : vec I V}

theorem Control.spans (ctrl : Control H X Y Z n l v)
    (hx : X.card=n) (hy : Y.card=n) (hz : Z.card=n) (hn : 0<n) :
    RealSpan H X Y Z := by
  intro p q w epq epw
  let U := Submodule.span ℝ {e | ∃ i ∈ X, ∃ j ∈ Y, ∃ k ∈ Z, H i j k ∧ e=edgeVector i j k}
  let a : I → Plane I V ⧸ U := fun i => U.mkQ (unitV (row i))
  let b : V → Plane I V ⧸ U := fun j => U.mkQ (unitV (col j))
  let c : V → Plane I V ⧸ U := fun k => U.mkQ (unitV (symb k))
  let : Module ℚ (Plane I V ⧸ U) := Module.compHom _ (Rat.castHom ℝ)
  have g : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, a i + b j + c k = 0 := by
    apply ctrl.complete hx hy hz hn
    intro i hi j hj k hk h
    unfold a b c
    rw [← map_add, ← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨i,hi,j,hj,k,hk,h,rfl⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < Z.card by omega)
  have a0 : ∀ i' ∈ X, a i' = a i := by
    intro r hr
    exact add_right_cancel (add_right_cancel ((g r hr j hj k hk).trans (g i hi j hj k hk).symm))
  have b0 : ∀ j' ∈ Y, b j' = b j := by
    intro s hs
    exact add_left_cancel (add_right_cancel ((g i hi s hs k hk).trans (g i hi j hj k hk).symm))
  have c0 : ∀ k' ∈ Z, c k' = c k := by
    intro t ht
    exact add_left_cancel ((g i hi j hj t ht).trans (g i hi j hj k hk).symm)
  rw [← Submodule.Quotient.mk_eq_zero U,← Submodule.mkQ_apply]
  simp only [map_add,map_sum,map_smul]
  change (∑ x ∈ X,p x • a x) + (∑ y ∈ Y,q y • b y) + (∑ z ∈ Z,w z • c z) = 0
  rw [sum_congr rfl (g:=fun x => p x • a i) (fun x h => by rw [a0 x h]),
      sum_congr (s₁:=Y) rfl (g:=fun y => q y • b j) (fun y h => by rw [b0 y h]),
      sum_congr (s₁:=Z) rfl (g:=fun z => w z • c k) (fun z h => by rw [c0 z h]),
      ← sum_smul,← sum_smul,← sum_smul,← epq,← epw,← smul_add,← smul_add,g i hi j hj k hk,smul_zero]

end Primrose.Slack
namespace Primrose
open Ten Finset Slack
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V] {a : I → V} {S : I → Finset V} {T : Finset I}
  {y z : I → V} {R : I → V → V → Prop} {u : ℕ}

def realRank (a : I → V) (T : Finset I) (y z : I → V)
    (R : I → V → V → Prop) : Prop :=
    RealSpan (live a R) (univ \ T) (univ \ T.image y) (univ \ T.image z)

theorem retained_rank {B : Finset I} {flag : Bool}
    (hm : Fintype.card I = Fintype.card V)
    (hh : B.card ≤ 1) (he : flag = false → B.card=0)
    (ha : ∀ i ∉ B, ∀ j ∉ B, a i=a j → i=j)
    (hleg : legal a S T y z) (hu : Damage.budget R u)
    (size : Enough (Fintype.card V - T.card) (T.card+u) T.card flag) :
    realRank a T y z R := by
  let n := Fintype.card V - T.card
  have hx : (univ \ T).card = n := by rw [card_univ_sdiff,hm]
  have hy : (univ \ T.image y).card = n := by rw [card_univ_sdiff,card_image_of_injOn hleg.1]
  have hz : (univ \ T.image z).card = n := by rw [card_univ_sdiff,card_image_of_injOn hleg.2.1]
  have ng : 0 < n := by unfold Enough at size; unfold n;omega
  have eq : Fintype.card V = n + T.card := by unfold n at *;omega
  exact (controlled hx hy hz eq hh he ha hu size).spans hx hy hz ng

/-- Theorem 1 uses this full domain, not just the zero-deletion case. -/
theorem lemma5 (h0 : ∀ i, 0 ∈ S i) (e : I ≃ V) (b : I)
    (ha : ∀ i, i ≠ b → a i = e i) (hleg : legal a S T y z)
    (hu : Damage.budget R u) (hm : 4*T.card+3*u+3 ≤ Fintype.card V) :
    realRank a T y z R ∧ Damage.positive a (fun _ => {0}) T y z R ∧
    Damage.positive a S T y z R ∧
    (4*(T.card+u) < Fintype.card V →
      (Damage.signed a S T y z R ↔
        target a - (∑ i ∈ T, offset a i (y i) (z i)) ∈ generated S (univ \ T))) := by
  let n := Fintype.card V - T.card
  have hx : (univ \ T).card = n := by rw [card_univ_sdiff,Fintype.card_congr e]
  have hy : (univ \ T.image y).card = n := by rw [card_univ_sdiff,card_image_of_injOn hleg.1]
  have hz : (univ \ T.image z).card = n := by rw [card_univ_sdiff,card_image_of_injOn hleg.2.1]
  have ng : 0 < n := by unfold n;omega
  have eq : Fintype.card V = n + T.card := by unfold n at *;omega
  have inj : ∀ i ∉ ({b} : Finset I), ∀ j ∉ ({b} : Finset I), a i=a j → i=j := by
    intro i hi j hj h
    rw [ha i (by simpa using hi),ha j (by simpa using hj)] at h
    exact e.injective h
  have ctrl := controlled (e:=true) hx hy hz eq (by simp) (by simp) inj hu (Or.inl (by omega))
  refine ⟨ctrl.spans hx hy hz ng,?_,lemma5_positive h0 e b ha hleg hu hm,lemma5_signed h0 e b ha hleg hu hm⟩
  apply ctrl.weights hx hy hz ng
  rintro i j k ⟨hk,nb⟩
  exact ⟨by rw [member,offset,hk,add_sub_cancel_right,sub_self];simp,nb⟩

theorem pure_rank (e : I ≃ V) (b : I) (ha : ∀ i, i ≠ b → a i = e i)
    (hu : Damage.budget R u) (hpos : 1 ≤ u) (hm : 3*u+2 ≤ Fintype.card V) :
    realRank a ∅ y z R := by
  apply retained_rank (B:={b}) (S:=fun _ => {0}) (flag:=true) (Fintype.card_congr e)
    (by simp) (by simp) _ (by simp [legal]) hu (Or.inr (Or.inl ⟨rfl,by simp;omega,by simp;omega⟩))
  intro i hi j hj h
  rw [ha i (by simpa using hi),ha j (by simpa using hj)] at h
  exact e.injective h

theorem bijective_rank (e : I ≃ V)
    (hu : Damage.budget R u) (hm : 3*u < Fintype.card V) :
    realRank e ∅ y z R :=
  retained_rank (B:=∅) (S:=fun _ => {0}) (flag:=false) (Fintype.card_congr e) (by simp)
    (by simp) (fun _ _ _ _ h => e.injective h) (by simp [legal]) hu
    (Or.inr (Or.inr ⟨rfl,rfl,by simpa [Nat.succ_le_iff]⟩))
end Primrose
