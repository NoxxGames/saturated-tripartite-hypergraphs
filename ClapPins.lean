module

public import ClapTables

@[expose] public section

/-! Marginal support and all single exact-one and unary pins after a legal history. -/

namespace Primrose.Clap
open Finset

variable {I : Type} [DecidableEq I] [Fintype I]
variable {H : I → I → I → Prop} {T : Finset I} {y z : I → I}
variable {i j k : I} {n : ℕ}

omit [DecidableEq I] in
lemma restrict_sum (U V : Finset I) (w : I → I → ℤ)
    (h : ∀ i j, w i j ≠ 0 → i ∈ U ∧ j ∈ V) :
    (∑ i ∈ U, ∑ j ∈ V, w i j) = ∑ i, ∑ j, w i j := by
  have hm : ∀ i ∈ U, ∑ j ∈ V, w i j = ∑ j, w i j := by
    intro i _
    apply sum_subset (subset_univ _)
    intro j _ hj
    by_contra hn
    exact hj (h i j hn).2
  rw [sum_congr rfl hm]
  refine sum_subset (subset_univ _) ?_
  intro i _ hi
  apply sum_eq_zero
  intro j _
  by_contra hn
  exact hi (h i j hn).1

lemma signed_on_box (hs : Host.signed H T y z) :
    ∃ w : Table I ℤ, margins (univ \ T) (univ \ T.image y) (univ \ T.image z) w ∧
      ∀ i j k, w i j k ≠ 0 → H i j k := by
  obtain ⟨w,h,hr,hc,hk⟩ := hs
  have good {i j k} (hne : w i j k ≠ 0) :
      i ∈ univ \ T ∧ j ∈ univ \ T.image y ∧ k ∈ univ \ T.image z := by
    obtain ⟨p,q,r,_⟩ := h i j k hne
    simp [p,q,r]
  refine ⟨w,⟨?_,?_,?_⟩,fun i j k ne => (h i j k ne).2.2.2⟩
  · intro i hi
    rw [restrict_sum _ _ _ (fun _ _ h => (good h).2),hr,ite_eq_right (mem_sdiff.mp hi).2]
  · intro j hj
    rw [restrict_sum _ _ (fun i k => w i j k) (fun _ _ h => ⟨(good h).1,(good h).2.2⟩),
        hc,ite_eq_right (mem_sdiff.mp hj).2]
  · intro k hkk
    rw [restrict_sum _ _ (fun i j => w i j k) (fun _ _ h => ⟨(good h).1,(good h).2.1⟩),
        hk,ite_eq_right (mem_sdiff.mp hkk).2]

lemma remaining (f : I → I) (hi : i ∉ T) (j : I) :
    univ \ (insert i T).image (Function.update f i j) = (univ \ T.image f).erase j := by
  have h : T.image (Function.update f i j) = T.image f := by
    apply image_congr
    intro a ha
    exact Function.update_of_ne (show a ≠ i from fun he => hi (he ▸ ha)) _ _
  rw [image_insert,Function.update_self,h,sdiff_insert]

omit [Fintype I] [DecidableEq I] in
lemma joint_of_strict {X Y Z : Finset I} (hv : Host.fractional true H X Y Z)
    {w : Table I ℤ} (hw : margins X Y Z w)
    (hs : ∀ i j k, w i j k ≠ 0 → H i j k) :
    ∃ v : Table I ℚ, compatible H X Y Z v w ∧
      (∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, H i j k → 0 < v i j k) := by
  obtain ⟨v,h,hr,hc,hk⟩ := hv
  refine ⟨v,compatibility ⟨hr,hc,hk⟩ hw ?_,?_⟩
  · intro i hi j hj k hkk
    obtain ⟨hl,ha,hp⟩ := h i hi j hj k hkk
    exact ⟨hl, fun hn => not_ne_iff.mp (mt ha hn), fun he =>
      not_ne_iff.mp (fun hne => (hp rfl (hs _ _ _ hne)).ne' he)⟩
  · exact fun i hi j hj k hkk => (h i hi j hj k hkk).2.2 rfl

/-- Forcing a single incident tuple produces a lift on the *old*
residue. Both tables are one on the chosen edge and zero on its competitors.
Every disjoint present edge keeps strictly positive fractional mass. -/
theorem force_one (hc : Host.certs H n) (ht : T.card < n)
    (hl : Host.legal H T y z) (hi : i ∉ T) (hj : j ∉ T.image y)
    (hk : k ∉ T.image z) (he : H i j k) :
    ∃ (v : Table I ℚ) (w : Table I ℤ),
      compatible H (univ \ T) (univ \ T.image y) (univ \ T.image z) v w ∧
      v i j k = 1 ∧ w i j k = 1 ∧
      (∀ b c, (b,c) ≠ (j,k) → v i b c = 0 ∧ w i b c = 0) ∧
      (∀ a c, (a,c) ≠ (i,k) → v a j c = 0 ∧ w a j c = 0) ∧
      (∀ a b, (a,b) ≠ (i,j) → v a b k = 0 ∧ w a b k = 0) ∧
      (∀ a ∈ univ \ insert i T, ∀ b ∈ (univ \ T.image y).erase j,
       ∀ c ∈ (univ \ T.image z).erase k, H a b c → 0 < v a b c) := by
  have hl' := Host.step hl hi hj hk he
  obtain ⟨hs,hf⟩ := hc _ (by rw [card_insert_of_notMem hi];omega) _ _ hl'
  obtain ⟨w, hw, hws⟩ := signed_on_box hs
  rw [sdiff_insert,remaining y hi,remaining z hi] at hf hw
  obtain ⟨v,hv,h₁,h₂,h₃⟩ := hf
  have hp := back_compatible (mem_sdiff.mpr ⟨mem_univ i,hi⟩) (mem_sdiff.mpr ⟨mem_univ j,hj⟩)
    (mem_sdiff.mpr ⟨mem_univ k,hk⟩) he (v:=v) ⟨h₁,h₂,h₃⟩ hw
      (fun a ha b hb c hc =>
       let q := hv a ha b hb c hc
       ⟨q.1,q.2.1,q.2.2 rfl,hws _ _ _⟩)
  refine ⟨back i j k v,back i j k w,hp,?_,?_,?_,?_,?_,?_⟩
  · simp [back]
  · simp [back]
  · intro b c hn
    simp [back,show ¬(b=j ∧ c=k) from fun ⟨h,g⟩ => hn (Prod.ext h g)]
  · intro a c hn
    simp [back,show ¬(a=i ∧ c=k) from fun ⟨h,g⟩ => hn (Prod.ext h g)]
  · intro a b hn
    simp [back,show ¬(a=i ∧ b=j) from fun ⟨h,g⟩ => hn (Prod.ext h g)]
  · intro a ha b hb c hc hd
    rw [sdiff_insert] at ha
    simpa [back,(mem_erase.mp ha).1,(mem_erase.mp hb).1,(mem_erase.mp hc).1] using
      (hv a ha b hb c hc).2.2 rfl hd

/-- At least two distinct alternatives at each remaining row.
They can share a column or a symbol. They cannot be the same physical pair. -/
def two (H : I → I → I → Prop) (n : ℕ) : Prop :=
  ∀ T : Finset I, T.card < n → ∀ y z, Host.legal H T y z →
    ∀ i, i ∉ T → ∀ j k, ∃ b c, b ∉ T.image y ∧ c ∉ T.image z ∧
      H i b c ∧ (b,c) ≠ (j,k)

/-- Positive unary pins index incident exact-one tuples as well.
Every pinned system has a rational and a signed solution with compatible
support, including the complementary unary coordinates. -/
def all_pins (H : I → I → I → Prop) (n : ℕ) : Prop :=
  ∀ T : Finset I, T.card < n → ∀ y z, Host.legal H T y z →
    ∀ i ∉ T, ∀ j ∉ T.image y, ∀ k ∉ T.image z, H i j k →
      ∀ b : Bool, ∃ (v : Table I ℚ) (w : Table I ℤ),
        compatible H (univ \ T) (univ \ T.image y) (univ \ T.image z) v w ∧
        v i j k = (if b then 1 else 0) ∧ w i j k = (if b then 1 else 0)

theorem pin_every_assignment (hc : Host.certs H n) (h2 : two H n) : all_pins H n := by
  intro R hR f g hl a ha b hb c hcc h bit
  cases bit with
  | true =>
    obtain ⟨v,w,hvw,oneV,oneW,_⟩ := force_one hc hR hl ha hb hcc h
    exact ⟨v,w,hvw,oneV,oneW⟩
  | false =>
    obtain ⟨j,k,hj,hk,he,ne⟩ := h2 R hR f g hl a ha b c
    obtain ⟨v,w,hvw,_,_,slot,_⟩ := force_one hc hR hl ha hj hk he
    exact ⟨v,w,hvw,(slot b c (Ne.symm ne)).1,(slot b c (Ne.symm ne)).2⟩

/- Any rational solution with maximal support contains all signed-positive
and signed-negative coordinates of the joint solution, for both unary bits. -/
omit [Fintype I] [DecidableEq I] in
lemma transfer {X Y Z : Finset I} {u v : Table I ℚ} {w : Table I ℤ}
    (h : compatible H X Y Z v w)
    (sup : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z,
      (v i j k ≠ 0 → u i j k ≠ 0) ∧ (1-v i j k ≠ 0 → 1-u i j k ≠ 0)) :
    ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z,
      (w i j k ≠ 0 → u i j k ≠ 0) ∧ (1-w i j k ≠ 0 → 1-u i j k ≠ 0) := by
  intro i hi j hj k hk
  obtain ⟨_,_,_,z₀,z₁⟩ := h.2.2 i hi j hj k hk
  have hv := sup i hi j hj k hk
  exact ⟨fun a => hv.1 (mt z₀ a),fun a => hv.2 (mt z₁ a)⟩

end Primrose.Clap
