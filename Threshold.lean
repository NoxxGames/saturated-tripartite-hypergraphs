module

public import SharpBoundary
public import Theorem1

@[expose] public section

namespace Primrose
open Ten Finset Slack SignedPart
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V] {a : I → V} {S : I → Finset V} {T : Finset I}
  {y z : I → V} {R : I → V → V → Prop} {u : ℕ}

theorem regular_improved (h0 : ∀ i, 0 ∈ S i)
    (e : I ≃ V) (b : I) (ha : ∀ i, i ≠ b → a i = e i)
    (hu : Damage.budget R u)
    (hm : 3*T.card+2*u+2 < Fintype.card V)
    (hm' : 4*(T.card+u) < Fintype.card V) : Regular a S T y z R := by
  let A := insert (e b) (T.image e)
  have hA : A.card ≤ T.card+1 := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  have hY : (T.image y).card ≤ T.card := card_image_le
  have hZ : (T.image z).card ≤ T.card := card_image_le
  refine @regular_of_representatives I V _ _ _ _ _ a S T y z R u h0 hu (by omega) A e.symm ?_ ?_
  · intro x hx
    have ne : e.symm x ≠ b := by
      intro h
      exact hx (mem_insert.mpr (Or.inl (by rw [← h, e.apply_symm_apply])))
    refine ⟨?_,(ha _ ne).trans (e.apply_symm_apply _)⟩
    exact fun hi => hx (mem_insert_of_mem (mem_image.mpr ⟨e.symm x,hi,e.apply_symm_apply _⟩))
  · exact ⟨by omega, by omega, by omega, by omega⟩

theorem real_of_regular (reg : Regular a (fun _ => {0}) T y z R) :
    realRank a T y z R := by
  let X := univ \ T
  let Y := univ \ T.image y
  let Z := univ \ T.image z
  intro p q w epq epw
  let U := Submodule.span ℝ {v | ∃ i ∈ X, ∃ j ∈ Y, ∃ k ∈ Z, live a R i j k ∧ v=edgeVector i j k}
  let f : I → Plane I V ⧸ U := fun i => U.mkQ (unitV (Balance.row i))
  let g : V → Plane I V ⧸ U := fun j => U.mkQ (unitV (Balance.col j))
  let h : V → Plane I V ⧸ U := fun k => U.mkQ (unitV (Balance.symb k))
  have laws : Laws (Live a (fun _ => {0}) T y z R) f g (fun k => -h k) := by
    intro i j k hh
    obtain ⟨hi,hj,hk,off,ok⟩ := hh
    have he : k = a i + j := by
      have := sub_eq_zero.mp (mem_singleton.mp off)
      exact sub_eq_iff_eq_add.mp this
    apply eq_neg_of_add_eq_zero_left
    unfold f g h
    rw [← map_add,← map_add,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩,j,mem_sdiff.mpr ⟨mem_univ _,hj⟩,
      k,mem_sdiff.mpr ⟨mem_univ _,hk⟩,⟨he,ok⟩,rfl⟩
  obtain ⟨D,B,C,hf,hg,hh,_⟩ := reg _ _ _ laws
  have kill : ∀ x, D x = 0 := by
    intro x
    have h1 : (Fintype.card V:ℝ) • D x = 0 := by
      rw [Nat.cast_smul_eq_nsmul,← map_nsmul,card_nsmul_eq_zero,map_zero]
    exact (smul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have a0 : ∀ i ∈ X, f i=B := by
    intro i hi
    rw [hf i (mem_sdiff.mp hi).2,kill,add_zero]
  have b0 : ∀ j ∈ Y, g j=C := by
    intro j hj
    rw [hg j (mem_sdiff.mp hj).2,kill,add_zero]
  have c0 : ∀ k ∈ Z, h k= -(B+C) := by
    intro k hk
    have t := hh k (mem_sdiff.mp hk).2
    rw [kill,add_zero] at t
    rw [← t,neg_neg]
  rw [← Submodule.Quotient.mk_eq_zero U,← Submodule.mkQ_apply]
  simp only [map_add,map_sum,map_smul]
  change (∑ i ∈ X,p i • f i) + (∑ j ∈ Y,q j • g j) + (∑ k ∈ Z,w k • h k) = 0
  rw [sum_congr rfl (g:=fun x => p x • B) (fun x h => by rw [a0 x h]),
      sum_congr (s₁:=Y) rfl (g:=fun y => q y • C) (fun y h => by rw [b0 y h]),
      sum_congr (s₁:=Z) rfl (g:=fun z => w z • (-(B+C))) (fun z h => by rw [c0 z h]),
      ← sum_smul,← sum_smul,← sum_smul]
  change ∑ i ∈ X,p i = ∑ j ∈ Y,q j at epq
  change ∑ i ∈ X,p i = ∑ k ∈ Z,w k at epw
  rw [← epq,← epw,← smul_add,← smul_add,add_neg_cancel,smul_zero]

/-- In the absence of deletions the rank threshold is strictly above
max(4r, 3r+2). For u positive the strict inequality m > 4(r+u) suffices. -/
theorem rank_sharp_upper (h0 : ∀ i,0∈S i) (e : I ≃ V) (b : I)
    (ha : ∀ i,i≠b → a i=e i) (hl : legal a S T y z) (hu : Damage.budget R u)
    (h : 4*(T.card+u)<Fintype.card V)
    (h3 : u=0 → 3*T.card+2 < Fintype.card V) :
    realRank a T y z R ∧
    (Damage.signed a S T y z R ↔
      target a - (∑ i ∈ T, offset a i (y i) (z i)) ∈ generated S (univ \ T)) := by
  have h4 : 3*T.card+2*u+2 < Fintype.card V := by
    by_cases h' : u=0
    · simpa [h'] using h3 h'
    omega
  exact ⟨real_of_regular (regular_improved (fun i => mem_singleton_self _) e b ha hu h4 h),
    regular_signed (Fintype.card_congr e) hl (regular_improved h0 e b ha hu h4 h)⟩

theorem mixed_bounds (m r u : ℕ) :
    (4*r+3*u+3 ≤ m ∧ 4*(r+u)<m) ↔ 4*(r+u)+3-min u 2 ≤ m := by omega

def Joint (C : ℤ) : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    [AddCommGroup V] (e : I ≃ V) (b : I)
    (a : I → V) (S : I → Finset V) (T : Finset I) (y z : I → V)
    (R : I → V → V → Prop) (u : ℕ),
    (∀ i,i≠b → a i=e i) → (∀ i, 0∈S i) → legal a S T y z → Damage.budget R u →
    4*((T.card:ℤ)+u)+C ≤ Fintype.card V →
    realRank a T y z R ∧ Damage.positive a (fun _ => {0}) T y z R ∧
    Damage.positive a S T y z R ∧
    (Damage.signed a S T y z R ↔ target a - (∑ i ∈ T, offset a i (y i) (z i)) ∈ generated S (univ \ T))

theorem lemma5_least : IsLeast {C : ℤ | Joint C} 3 := by
  constructor
  · intro I V _ _ _ _ _ e b a S T y z R u ha hz hl hu size
    obtain ⟨f,g,h,p⟩ := lemma5 hz e b ha hl hu (by omega)
    exact ⟨f,g,h,p (by omega)⟩
  · intro C h
    change Joint C at h
    by_contra! low
    obtain ⟨T,y,z,w⟩ := Sharp.Cyclic.uniform 1 (by decide)
    obtain ⟨e,b,eb⟩ := w.near
    have m := w.order
    have t := w.size
    have low' : C < 3 := low
    exact w.damage (h _ _ e b _ _ _ _ _ _ 0 eb
      (fun i => by rw [w.onlyNeutral i];simp) w.pinned w.budget (by omega)).2.2.1

def Pure (C : ℤ) : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    [AddCommGroup V] (e : I ≃ V) (b : I)
    (a : I → V) (S : I → Finset V) (R : I → V → V → Prop) (u : ℕ),
    (∀ i,i≠b → a i=e i) → (∀ i, 0∈S i) → Damage.budget R u → 1≤u →
    3*(u:ℤ)+C ≤ Fintype.card V →
    Damage.positive a S ∅ (fun _ => 0) (fun _ => 0) R

theorem proposition12_least : IsLeast {C : ℤ | Pure C} 2 := by
  constructor
  · intro I V _ _ _ _ _ e b a S R u ha hz hu pos size
    exact positive_pure hz e b ha hu pos (by omega)
  · intro C h
    change Pure C at h
    by_contra! low
    obtain ⟨m,⟨e,b,ha⟩,hz,_,hu,_,_,_,_,neg⟩ := Sharp.Four.counterexample
    exact (neg (fun _ => 0) (fun _ => 0)).2
      (h _ _ e b _ _ _ 1 ha hz hu le_rfl (by omega))
end Primrose
