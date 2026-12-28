module

public import CloneGame

@[expose] public section

/-!
# Theorem 11: physical padding and its edge bound

Count each row by the four combinations of original and copied columns
and symbols. This equivalent estimate avoids any assumption that a copied
column and a copied symbol arose in the same neutral triple.
-/

namespace Primrose
open Finset Ten

namespace Clones
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {p : ℕ}

omit [AddCommGroup G] in
lemma count_permutation (X : Finset G) (f : G ≃ G) :
    (∑ g : G, if f g ∈ X then 1 else 0) = X.card := by
  rw [Fintype.sum_equiv f _ (fun h => if h ∈ X then (1:ℕ) else 0)
    (fun _ => rfl)]
  simp

/-- Original-original contributes m times the list size. Each of the
three other rectangles contributes at most p times that size. -/
lemma row_bound (X : Finset G) (u : G) (y z : Fin p ↪ G) :
    (∑ j : Side G p, ∑ k : Side G p,
      if down z k - down y j - u ∈ X then 1 else 0) ≤
        (Fintype.card (Side G p)+2*p)*X.card := by
  let M := fun j k : G => if k-j-u ∈ X then (1:ℕ) else 0
  have hc : ∀ j : G, ∑ k, M j k = X.card :=
    fun j => count_permutation X ((Equiv.subRight j).trans (Equiv.subRight u))
  have hs : ∀ k : G, ∑ j, M j k = X.card :=
    fun k => count_permutation X ((Equiv.subLeft k).trans (Equiv.subRight u))
  have h₀ : (∑ j : G, ∑ k : Side G p, M j (down z k)) = (Fintype.card G+p)*X.card := by
    rw [sum_comm,Fintype.sum_sum_type]
    simp only [hs,sum_const,card_univ,smul_eq_mul,Fintype.card_fin,add_mul]
  have h₁ : ∀ j : Fin p, (∑ k : Fin p, M (y j) (z k)) ≤ X.card := by
    intro j
    rw [← hc (y j)]
    rw [← sum_image (f:=M (y j)) (s:=univ) (g:=(z : Fin p → G)) z.injective.injOn]
    exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h₂ : (∑ j : Fin p, ∑ k : Side G p, M (y j) (down z k)) ≤ 2*p*X.card := by
    calc
      _ ≤ ∑ _j : Fin p, (X.card + X.card) := by
        apply sum_le_sum
        intro j _
        rw [Fintype.sum_sum_type]
        exact Nat.add_le_add (hc (y j)).le (h₁ j)
      _ = _ := by simp [two_mul,add_mul,mul_add]
  change (∑ j : Side G p, ∑ k : Side G p, M (down y j) (down z k)) ≤ _
  rw [Fintype.sum_sum_type, Fintype.card_sum,Fintype.card_fin,add_mul (Fintype.card G+p)]
  exact Nat.add_le_add h₀.le h₂

theorem count {S : G → Finset G} (a : G → G) {e : ℕ}
    (hct : (∑ i, (S i).card) ≤ Fintype.card G + e)
    {x : Fin p ↪ G} (zeroOnly : ∀ j, S (x j) = {0}) (y z : Fin p ↪ G) :
    (Host.edges (Host.chart (row a x) (down y) (down z) (lists S x))).card ≤
      (Fintype.card (Side G p)+2*p)*(Fintype.card (Side G p)+e) := by
  classical
  have hs : (∑ i, (lists S x i).card) ≤ Fintype.card (Side G p)+e := by
    rw [Fintype.sum_sum_type,Fintype.card_sum,Fintype.card_fin]
    change (∑ i, (S i).card) + (∑ j : Fin p, (S (x j)).card) ≤ _
    simp only [zeroOnly,card_singleton,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    omega
  rw [Host.edges,card_filter,Fintype.sum_prod_type]
  apply le_trans _ (Nat.mul_le_mul_left _ hs)
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i _
  rw [Fintype.sum_prod_type]
  simp only [Host.chart]
  refine le_trans (le_of_eq ?_) (row_bound (lists S x i) (row a x i) y z)
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split <;> simp_all only [ite_true,ite_false]

end Clones

open Clones

/-- The algebraic and incidence part of padding for Theorem 11.
G is the original label group. The physical side is G ⊕ Fin p. -/
theorem padded_construction {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {a : G → G} {S : G → Finset G} (p k e : ℕ) (b : G)
    (ha : ∀ i, i ≠ b → a i = i) (hz : ∀ i, 0 ∈ S i)
    (hs : saturated S univ (Ten.target a)) (hc : completePairs a S)
    (hsp : (special S univ).card ≤ 3*k-1)
    (hg : ∀ T : Finset G, T.card ≤ k → Ten.generated S (univ \ T) = ⊤)
    (hn : ¬ canA S (k+1) univ (Ten.target a))
    (hct : (∑ i, (S i).card) ≤ Fintype.card G + e)
    (enough : p + 3*k + 1 ≤ Fintype.card G) (room : 2*p ≤ Fintype.card G + 1)
    (hk : 1 ≤ k) :
    ∃ (ap cp zp : (G ⊕ Fin p) → G) (Sp : (G ⊕ Fin p) → Finset G),
      (∀ i, 0 ∈ Sp i) ∧ Host.copies ap (p+1) ∧ Host.copies cp p ∧ Host.copies zp p ∧
      Host.sat (Host.chart ap cp zp Sp) ∧ Host.complete (Host.chart ap cp zp Sp) ∧
      (Host.edges (Host.chart ap cp zp Sp)).card ≤
        (Fintype.card (G ⊕ Fin p) + 2*p)*(Fintype.card (G ⊕ Fin p)+e) ∧
      (∀ T : Finset (G ⊕ Fin p), T.card ≤ k → Ten.generated Sp (univ \ T)=⊤) ∧
      ¬ canA Sp (k+1) univ (Host.charge ap cp zp) := by
  obtain ⟨x,y,z,hz',huniq,_,neutral⟩ := choose_neutral_copies (S:=S) p b ha hz (by omega) room
  exact ⟨row a x, down y, down z, lists S x, fun i => hz (down x i),
    copy_rows ha huniq, copy_side y, copy_side z,
    saturate neutral hz' hs,full hc x y z,count a hct hz' y z,
    generation hz' hg,reject neutral hz' hn⟩

end Primrose
