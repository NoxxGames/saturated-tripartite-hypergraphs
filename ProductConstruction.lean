module

public import ProductGame

@[expose] public section

/-!
# Placing the axis and split interval lists

This works over arbitrary coordinate moduli. The homogeneous specialization
below has exactly d interval rows and d−1 unrestricted axis rows.
-/

namespace Primrose
open Finset Ten
namespace ProductRows

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

omit [DecidableEq J] in
lemma allocate (J : Type) [Fintype J] (l : ℕ) (d : 2 ≤ Fintype.card J)
    (room : Fintype.card J - 1 + Fintype.card J * l ≤ Fintype.card I)
    (p : I) :
    ∃ (R : Finset I) (parts : J → Finset I), p ∈ R ∧
       R.card = Fintype.card J - 1 ∧ (∀ j, (parts j).card = l) ∧
       (∀ j, Disjoint R (parts j)) ∧
       (∀ j k, j ≠ k → Disjoint (parts j) (parts k)) := by
  let A := Fin (Fintype.card J - 1)
  let K := A ⊕ (J × Fin l)
  have hk : Fintype.card K ≤ Fintype.card I := by
    simpa only [K,A,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using room
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hk
  let v : A := ⟨0,by omega⟩
  let sw := Equiv.swap (e (Sum.inl v)) p
  let f := fun x : K => sw (e x)
  have hi : Function.Injective f := sw.injective.comp e.injective
  let top := fun t : A => f (Sum.inl t)
  let cell := fun (j : J) (k : Fin l) => f (Sum.inr (j,k))
  refine ⟨univ.image top,fun j => univ.image (cell j), ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_image.mpr ⟨v,mem_univ _,Equiv.swap_apply_left _ _⟩
  · have hu : Function.Injective top := fun _ _ eq => Sum.inl.inj (hi eq)
    rw [card_image_of_injective _ hu,card_univ,Fintype.card_fin]
  · intro j
    have hu : Function.Injective (cell j) :=
      fun _ _ eq => congrArg Prod.snd (Sum.inr.inj (hi eq))
    rw [card_image_of_injective _ hu,card_univ,Fintype.card_fin]
  · intro j
    apply disjoint_left.mpr
    intro i h₁ h₂
    obtain ⟨a,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨z,_,he⟩ := mem_image.mp h₂
    have bad : (Sum.inr (j,z) : K) = Sum.inl a := hi he
    contradiction
  · intro j k ne
    apply disjoint_left.mpr
    intro i h₁ h₂
    obtain ⟨a,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨z,_,he⟩ := mem_image.mp h₂
    exact ne (congrArg Prod.fst (Sum.inr.inj (hi he.symm)))

lemma placement (q : J → ℕ) [∀ j, NeZero (q j)] (l : ℕ)
    (hd : 2 ≤ Fintype.card J) (hl : 1 ≤ l) (hq : ∀ j, l+2 ≤ q j)
    (room : Fintype.card J - 1 + Fintype.card J * l ≤ Fintype.card I) (p : I) :
    ∃ (S : I → Finset (Grid q)) (C : Layout I J q l S), p ∈ C.roots := by
  classical
  obtain ⟨R,P,hp,hs,hw,hdis,hsep⟩ := allocate J l hd room p
  have hsplit (j : J) : ∃ W : I → ℕ, (∑ i ∈ P j, W i) = q j-2 ∧ ∀ i ∈ P j, 0 < W i := by
    obtain ⟨W,w,h⟩ := Construction.distribute (P j) hl (hw j).ge
      (show l ≤ q j-2 by have := hq j;omega)
    have he : ((P j).filter fun i => 0 < W i) = P j :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [h,hw])
    exact ⟨W,w,filter_eq_self.mp he⟩
  choose W htotal hpos using hsplit
  obtain ⟨j₀,_⟩ := card_pos.mp (show 0 < (univ : Finset J).card by rw [card_univ];omega)
  let pred := fun i : I => ∃ j, i ∈ P j
  let label := fun i => if h : pred i then Classical.choose h else j₀
  have lab : ∀ j, ∀ i ∈ P j, label i = j := by
    intro j i hi
    have h : pred i := ⟨j,hi⟩
    unfold label
    rw [dite_eq_left h]
    by_contra he
    exact disjoint_left.mp (hsep _ _ he) (Classical.choose_spec h) hi
  let w := fun i => W (label i) i
  let S := fun i => if i ∈ R then axes q else if pred i then
    segment q (label i) (w i) else ({0} : Finset (Grid q))
  have ht (j : J) : (∑ i ∈ P j,w i)=q j-2 := by
    rw [sum_congr rfl (show ∀ i ∈ P j, w i = W j i from
      fun i hi => by unfold w;rw [lab _ _ hi]),htotal]
  let hgood : Layout I J q l S := by
    refine ⟨R,P,w,hd,hl,hq,hs,hw,hdis,hsep,ht,?_,?_,?_,?_⟩
    · intro j i hi
      unfold w;rw [lab j i hi]
      exact hpos _ _ hi
    · intro i hi
      simp [S,hi]
    · intro j i hi
      have hn : i ∉ R := disjoint_left.mp (hdis j).symm hi
      have h : pred i := ⟨j,hi⟩
      rw [show S i = segment q (label i) (w i) by simp [S,hn,h],lab _ _ hi]
    · intro i hi h
      have hn : ¬pred i := fun ⟨j,hj⟩ => h j hj
      simp [S,hi,hn]
  exact ⟨S,hgood,hp⟩

/-- The cardinality needed for the constant-modulus specialization. -/
lemma room_pow {d q : ℕ} (hd : 2 ≤ d) (hq : 3 ≤ q) : 4*d ≤ q^d := by
  have base : 4*d ≤ 3^d := by
    induction d,hd using Nat.le_induction with
    | base => decide
    | succ i _ g =>
      rw [pow_succ]
      omega
  exact base.trans (Nat.pow_le_pow_left hq _)

end ProductRows
open ProductRows

/-- The heterogeneous construction in labelled coordinates. -/
theorem heterogeneous_construction {J : Type} [DecidableEq J] [Fintype J]
    (q : J → ℕ) [∀ j, NeZero (q j)] (l : ℕ) (hd : 2 ≤ Fintype.card J)
    (hl : 1 ≤ l) (hq : ∀ j, l+2 ≤ q j)
    (room : Fintype.card J - 1 + Fintype.card J * l ≤ Fintype.card (Grid q)) :
    ∃ (a : Grid q → Grid q) (S : Grid q → Finset (Grid q)) (b : Grid q),
      (∀ i, i ≠ b → a i = i) ∧
      (∀ i, 0 ∈ S i) ∧ saturated S univ (Ten.target a) ∧ completePairs a S ∧
      (special S univ).card = Fintype.card J - 1 + Fintype.card J * l ∧
      (∀ T : Finset (Grid q), T.card ≤ Fintype.card J - 1 + l - 1 →
        Ten.generated S (univ \ T) = ⊤) ∧
      (¬ canA S (Fintype.card J - 1 + l) univ (Ten.target a)) ∧
      (∑ i, (S i).card) = Fintype.card (Grid q) +
        (Fintype.card J * (∑ j, (q j-1)) - Fintype.card J) := by
  obtain ⟨j,_⟩ := card_pos.mp (show 0 < (univ : Finset J).card by rw [card_univ];omega)
  let u := axis q j 1
  have hn : u ≠ 0 := by
    intro h
    have he : (1 : ZMod (q j)) = 0 := inj j (h.trans (map_zero _).symm)
    exact Cyclic.one_not_zero (by have := hq j;omega) he
  obtain ⟨S,P,hp⟩ := placement q l hd hl hq room (-u)
  have he : u ∈ S (-u) := by rw [P.top _ hp]; exact axis_mem j 1
  let a := Construction.change (missing q)
  have hsum : Ten.target a = missing q := Construction.target_change _
  refine ⟨a,S,0,fun i hi => Construction.outside _ hi,P.zero,?_,
    Construction.complete _ P.zero hn he,P.special_card,P.generated_full,?_,P.count⟩
  · rw [hsum];exact P.sat
  · rw [hsum];exact P.rejection

/-- Proposition 7: exact count, signed span through d−1, and row rejection at d. -/
theorem product_construction (q d : ℕ) [NeZero q] (hq : 3 ≤ q) (hd : 2 ≤ d) :
    ∃ (a : (Fin d → ZMod q) → (Fin d → ZMod q))
       (S : (Fin d → ZMod q) → Finset (Fin d → ZMod q)) (b : Fin d → ZMod q),
      (∀ i, i ≠ b → a i = i) ∧
      (∀ i, 0 ∈ S i) ∧ saturated S univ (Ten.target a) ∧ completePairs a S ∧
      (∀ T : Finset (Fin d → ZMod q), T.card ≤ d-1 → Ten.generated S (univ \ T) = ⊤) ∧
      (¬canA S d univ (Ten.target a)) ∧
      (∑ i, (S i).card) = q^d + (d^2*(q-1) - d) := by
  let Q : Fin d → ℕ := fun _ => q
  have hcard : Fintype.card (Grid Q) = q^d := by
    simp [Grid,Q,Fintype.card_pi,ZMod.card]
  have hsize : 4*d ≤ q^d := room_pow hd hq
  have room : Fintype.card (Fin d)-1+Fintype.card (Fin d)*1 ≤ Fintype.card (Grid Q) := by
    rw [Fintype.card_fin,hcard];omega
  obtain ⟨a,S,b,ha,hz,hs,hp,_,hg,hn,ct⟩ := heterogeneous_construction Q 1
    (by simpa using hd) le_rfl (fun _ => hq) room
  have hcount : (∑ i, (S i).card) = q^d + (d^2*(q-1) - d) := by
    rw [ct,hcard]
    simp [Q,pow_two,mul_assoc]
  rw [Fintype.card_fin,Nat.sub_add_cancel (by omega : 1 ≤ d)] at hn
  rw [Fintype.card_fin,Nat.sub_add_cancel (by omega : 1 ≤ d)] at hg
  exact ⟨a,S,b,ha,hz,hs,hp,hg,hn,hcount⟩

end Primrose
