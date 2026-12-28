module

public import HostGame

@[expose] public section

/-!
# Lifting the signed and positive exact-one tables for a prescribed selection

For each surviving vertex, label the local exact-one tuples by their unique
selected incident edge. Its mass also gives the unary 1 marginal. The unary
0 marginal is one minus this mass. All assertions use the actual incidence
lists at that residue, with no bound on constraint arity.
-/

namespace Primrose.Clap

open Finset
variable {I : Type} [DecidableEq I] {X Y Z : Finset I} {H : I → I → I → Prop}

abbrev Table (I A : Type) := I → I → I → A

def margins {A : Type} [AddCommMonoid A] [One A] (X Y Z : Finset I) (w : Table I A) : Prop :=
  (∀ i ∈ X, (∑ j ∈ Y,∑ k ∈ Z,w i j k) = 1) ∧
  (∀ j ∈ Y, (∑ i ∈ X,∑ k ∈ Z,w i j k) = 1) ∧
  (∀ k ∈ Z, (∑ i ∈ X,∑ j ∈ Y,w i j k) = 1)

/-- Joint BLP/AIP certificates with pointwise support inclusion, also
at the complementary unary values. Signed masses may be negative. -/
def compatible (H : I → I → I → Prop) (X Y Z : Finset I)
    (v : Table I ℚ) (w : Table I ℤ) : Prop :=
  margins X Y Z v ∧ margins X Y Z w ∧
  ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z,
    0 ≤ v i j k ∧ v i j k ≤ 1 ∧
    (¬H i j k → v i j k = 0) ∧
    (v i j k = 0 → w i j k = 0) ∧
    (1 - v i j k = 0 → 1 - w i j k = 0)

omit [DecidableEq I] in
lemma row_support {A : Type} {s : Finset A} (v : A → ℚ) (w : A → ℤ)
    (hv : ∑ r ∈ s, v r = 1) (hw : ∑ r ∈ s, w r = 1)
    (hpos : ∀ r ∈ s, 0 ≤ v r) (hs : ∀ r ∈ s, v r = 0 → w r = 0)
    {r : A} (hr : r ∈ s) :
    v r ≤ 1 ∧ (1 - v r = 0 → 1 - w r = 0) := by
  classical
  refine ⟨(single_le_sum hpos hr).trans hv.le,?_⟩
  intro h
  have he : ∑ t ∈ s.erase r,v t = 0 := by
    rw [sum_erase_eq_sub hr,hv,h]
  have h₀ := (sum_eq_zero_iff_of_nonneg (fun t ht =>
    hpos t (mem_of_mem_erase ht))).mp he
  have h₁ : (∑ t ∈ s.erase r, w t) = 0 :=
    sum_eq_zero (fun t ht => hs t (mem_of_mem_erase ht) (h₀ t ht))
  rw [sum_erase_eq_sub hr,hw] at h₁
  exact h₁

omit [DecidableEq I] in
lemma compatibility {v : Table I ℚ} {w : Table I ℤ}
    (hV : margins X Y Z v) (hW : margins X Y Z w)
    (hs : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, 0 ≤ v i j k ∧
      (¬H i j k → v i j k=0) ∧ (v i j k=0 → w i j k=0)) :
    compatible H X Y Z v w := by
  refine ⟨hV,hW,?_⟩
  intro i hi j hj k hk
  have h := hs i hi j hj k hk
  have t := row_support (s:=Y ×ˢ Z) (fun p => v i p.1 p.2) (fun p => w i p.1 p.2)
    (by rw [sum_product];exact hV.1 i hi) (by rw [sum_product];exact hW.1 i hi)
    (fun u hu => (hs i hi _ (mem_product.mp hu).1 _ (mem_product.mp hu).2).1)
    (fun u hu => (hs i hi _ (mem_product.mp hu).1 _ (mem_product.mp hu).2).2.2)
    (mem_product.mpr ⟨hj,hk⟩ : (j,k) ∈ Y ×ˢ Z)
  exact ⟨h.1,t.1,h.2.1,h.2.2,t.2⟩

section Extension
variable {A : Type} [AddCommMonoid A] [One A] {i j k : I}

def back (i j k : I) (v : Table I A) : Table I A := fun a b c =>
  if a=i ∧ b=j ∧ c=k then 1
  else if a≠i ∧ b≠j ∧ c≠k then v a b c else 0

lemma back_margin (_hi : i ∈ X) (hj : j ∈ Y) (hk : k ∈ Z)
    (v : Table I A)
    (hr : ∀ a ∈ X.erase i, (∑ b ∈ Y.erase j,∑ c ∈ Z.erase k,v a b c)=1)
    (a : I) (ha : a ∈ X) : (∑ b ∈ Y,∑ c ∈ Z,back i j k v a b c)=1 := by
  by_cases he : a=i
  · subst a
    rw [sum_eq_single_of_mem j hj (fun b _ h => by simp [back,h]),
      sum_eq_single_of_mem k hk (fun c _ h => by simp [back,h])]
    simp [back]
  have rt := hr a (mem_erase.mpr ⟨he,ha⟩)
  rw [← rt, ← sum_erase_add Y (fun b => ∑ c ∈ Z,back i j k v a b c) hj]
  have z : ∑ c ∈ Z,back i j k v a j c = 0 := by simp [back,he]
  rw [z,add_zero]
  apply sum_congr rfl
  intro b hb
  have ne := (mem_erase.mp hb).1
  rw [← sum_erase_add Z (fun c => back i j k v a b c) hk]
  have hz : back i j k v a b k = 0 := by simp [back,he]
  rw [hz,add_zero]
  apply sum_congr rfl
  intro c hc
  simp [back,he,ne,(mem_erase.mp hc).1]

lemma back_margins (hi : i ∈ X) (hj : j ∈ Y) (hk : k ∈ Z)
    {v : Table I A} (h : margins (X.erase i) (Y.erase j) (Z.erase k) v) :
    margins X Y Z (back i j k v) := by
  refine ⟨back_margin hi hj hk v h.1,?_,?_⟩
  · intro b hb
    have x := back_margin hj hi hk (fun b a c => v a b c) h.2.1 b hb
    simpa only [back,and_left_comm] using x
  · intro c hc
    have x := back_margin hk hi hj (fun c a b => v a b c) h.2.2 c hc
    simpa only [back,and_assoc,and_comm,and_left_comm] using x
end Extension

lemma back_compatible {i j k : I} (hi : i ∈ X) (hj : j ∈ Y) (hk : k ∈ Z)
    (hh : H i j k)
    {v : Table I ℚ} {w : Table I ℤ}
    (hv : margins (X.erase i) (Y.erase j) (Z.erase k) v)
    (hw : margins (X.erase i) (Y.erase j) (Z.erase k) w)
    (h : ∀ a ∈ X.erase i, ∀ b ∈ Y.erase j, ∀ c ∈ Z.erase k,
      0 ≤ v a b c ∧ (v a b c ≠ 0 → H a b c) ∧ (H a b c → 0 < v a b c) ∧
      (w a b c ≠ 0 → H a b c)) :
    compatible H X Y Z (back i j k v) (back i j k w) := by
  apply compatibility (back_margins hi hj hk hv) (back_margins hi hj hk hw)
  intro a ha b hb c hc
  unfold back
  split
  · rename_i he
    obtain ⟨rfl,rfl,rfl⟩ := he
    simp [hh]
  · split
    · rename_i hne
      obtain ⟨hn₁,hn₂,hn₃⟩ := hne
      obtain ⟨p,ph,q,qh⟩ := h a (mem_erase.mpr ⟨hn₁,ha⟩) b
        (mem_erase.mpr ⟨hn₂,hb⟩) c (mem_erase.mpr ⟨hn₃,hc⟩)
      exact ⟨p,fun hn => not_ne_iff.mp (mt ph hn),fun hz =>
        not_ne_iff.mp (fun hn => (q (qh hn)).ne' hz)⟩
    · simp

end Primrose.Clap
