module

public import ProductRepair
public import GameA

@[expose] public section

/-!
# The blocked coordinate pivot plan for the product construction

The second row set may depend on the actual choices for the free axis rows.
In particular no stronger preselected-coordinate hypothesis is required.
-/
namespace Primrose.ProductRows
open Finset Ten

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

omit [Fintype I] in
theorem first_pivots {V : Type} [AddCommGroup V] {S : I → Finset V}
    {T R : Finset I} {L : V} {n : ℕ}
    (hsub : R ⊆ T) (hc : canA S (n+R.card) T L) :
    ∃ f : I → V, (∀ i ∈ R, f i ∈ S i) ∧
    canA S n (T \ R) (L - ∑ i ∈ R, f i) := by
  induction R using Finset.induction_on generalizing T L with
  | empty =>
    refine ⟨fun _ => 0,by simp,?_⟩
    simpa using hc
  | @insert i R hi ih =>
    have h := insert_subset_iff.mp hsub
    have hR : R ⊆ T.erase i := subset_erase.mpr ⟨h.2,hi⟩
    rw [card_insert_of_notMem hi,Nat.add_succ, canA] at hc
    obtain ⟨x,hx,hc'⟩ := hc.2 i h.1
    obtain ⟨f,hf,hf'⟩ := ih hR hc'
    refine ⟨Function.update f i x,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with hi'|hr
      · subst j; rwa [Function.update_self]
      · have hn : j ≠ i := fun e => hi (e ▸ hr)
        rw [Function.update_of_ne hn]
        exact hf j hr
    · have he : T \ insert i R = (T.erase i) \ R := by
        ext j
        simp only [mem_sdiff, mem_erase, mem_insert,not_or]
        exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩,fun h => ⟨h.1.2,h.1.1,h.2⟩⟩
      rwa [he,sum_insert hi,Function.update_self,sum_update_of_notMem hi,sub_add_eq_sub_sub]

variable {q : J → ℕ} [∀ j, NeZero (q j)] {l : ℕ} {S : I → Finset (Grid q)}

namespace Layout

variable (P : Layout I J q l S)
include P

lemma generated_full (T : Finset I) (hT : T.card ≤ (Fintype.card J - 1) + l - 1) :
    generated S (univ \ T) = ⊤ := by
  have gen (i : I) (hi : i ∉ T) (x : Grid q) (hx : x ∈ S i) :
      x ∈ generated S (univ \ T) :=
    AddSubgroup.subset_closure (k:={z | ∃ j ∈ univ \ T, z ∈ S j})
      ⟨i, mem_sdiff.mpr ⟨mem_univ _,hi⟩,hx⟩
  have unit (j : J) : axis q j 1 ∈ generated S (univ \ T) := by
    have h : T.card < (P.roots ∪ P.part j).card := by
      rw [card_union_of_disjoint (P.dis j),P.rootSize,P.size]
      have := P.pos
      omega
    obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card h
    apply gen _ hn
    rcases mem_union.mp hi with hr|hseg
    · rw [P.top _ hr]
      exact axis_mem _ _
    · rw [P.low j i hseg]
      refine mem_image.mpr ⟨1,Cyclic.one_low ?_ (P.positive j i hseg),rfl⟩
      have := P.qbig j
      omega
  apply top_unique
  intro x _
  rw [← expand x]
  refine AddSubgroup.sum_mem _ ?_
  intro j _
  have h := (generated S (univ \ T)).nsmul_mem (unit j) (x j).val
  rwa [← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] at h

lemma rejection : ¬ canA S ((Fintype.card J-1)+l) univ (missing q) := by
  intro hc
  rw [← P.rootSize, Nat.add_comm] at hc
  obtain ⟨f,hf,hf'⟩ := first_pivots (subset_univ P.roots) hc
  obtain ⟨j,hj⟩ := untouched (R:=P.roots) (by have := P.dim;rw [P.rootSize];omega)
    f (fun i hi => (P.top _ hi) ▸ hf i hi)
  have hp : P.part j ⊆ univ \ P.roots := fun i hi =>
    mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (P.dis j).symm hi⟩
  have hstep : canA S (0+(P.part j).card) (univ \ P.roots)
      (missing q - ∑ i ∈ P.roots, f i) := by rwa [P.size,zero_add]
  obtain ⟨g,hg,hg'⟩ := first_pivots hp hstep
  rw [canA] at hg'
  have hker : generated S ((univ \ P.roots) \ P.part j) ≤
      (Pi.evalAddMonoidHom (fun i => ZMod (q i)) j).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro x ⟨i,hi,hx⟩
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    exact P.origin i (mem_sdiff.mp h₁).2 h₂ _ hx
  have he := hker hg'
  change ((missing q - ∑ i ∈ P.roots,f i) - ∑ i ∈ P.part j,g i) j = 0 at he
  rw [Pi.sub_apply,Pi.sub_apply,hj, sub_zero, sub_eq_zero] at he
  exact P.at_coordinate j g hg he.symm

omit [Fintype I] in
lemma bigAxis (j : J) : 1 < (axes q).card := by
  have hn : axis q j 1 ≠ 0 := by
    intro h
    have he : (1 : ZMod (q j)) = 0 := inj j (h.trans (map_zero _).symm)
    exact Cyclic.one_not_zero (by have := P.qbig j;omega) he
  exact one_lt_card.mpr ⟨_,axis_mem _ _,_,mem_insert_self _ _,hn⟩

lemma special_eq : special S univ = P.roots ∪ univ.biUnion P.part := by
  apply Subset.antisymm
  · intro i hi
    have hc := (mem_filter.mp hi).2
    by_contra hn
    have h₁ := not_or.mp (mt mem_union.mpr hn)
    have h₂ : ∀ j, i ∉ P.part j :=
      fun j h => h₁.2 (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)
    rw [P.rest i h₁.1 h₂,card_singleton] at hc
    omega
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with hr|hp
    · have hd := P.dim
      obtain ⟨j,_⟩ := card_pos.mp (show 0 < (univ : Finset J).card by rw [card_univ];omega)
      rw [P.top i hr]
      exact P.bigAxis j
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    have h := P.bound hj
    have h' := P.qbig j
    rw [P.low j i hj,seg_size _ _ (by omega)]
    have := P.positive j i hj
    omega

omit [Fintype I] in
lemma disall : Disjoint P.roots (univ.biUnion P.part) :=
  (disjoint_biUnion_right ..).mpr (fun j _ => P.dis j)

omit [Fintype I] in
lemma pairall : (↑(univ : Finset J) : Set J).PairwiseDisjoint P.part :=
  fun i _ j _ h => P.pairwise i j h

lemma special_card :
    (special S univ).card = Fintype.card J - 1 + Fintype.card J * l := by
  rw [P.special_eq,card_union_of_disjoint P.disall,card_biUnion P.pairall,P.rootSize]
  simp [P.size]

lemma count :
    (∑ i, (S i).card) =
      Fintype.card I + (Fintype.card J * (∑ j, (q j-1)) - Fintype.card J) := by
  let K := special S univ
  let a := fun i => (S i).card - 1
  have he : (∑ i, (S i).card) = Fintype.card I + (∑ i ∈ K, a i) := by
    have hh : ∀ i, (S i).card = 1 + a i := by
      intro i
      have hi : 0 < (S i).card := card_pos.mpr ⟨_,P.zero i⟩
      unfold a
      omega
    have ht : (∑ i ∈ K, a i) = ∑ i, a i := by
      apply sum_subset (subset_univ _)
      intro i _ h
      have hl : ¬ 1 < (S i).card := fun h' => h (mem_filter.mpr ⟨mem_univ _,h'⟩)
      unfold a
      omega
    rw [ht]
    simp_rw [hh]
    simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
  let m := ∑ j, (q j-1)
  have hroot : (∑ i ∈ P.roots, a i) = (Fintype.card J -1)*m := by
    have ht : ∀ i ∈ P.roots, a i = m := by
      intro i hi
      simp [a,P.top i hi,axes_size,m]
    rw [sum_congr rfl ht,sum_const,smul_eq_mul,P.rootSize]
  have hpart : ∀ j, (∑ i ∈ P.part j, a i) = q j-2 := by
    intro j
    rw [← P.widths j]
    apply sum_congr rfl
    intro i hi
    have := P.qbig j
    have h := P.bound hi
    unfold a
    rw [P.low _ _ hi,seg_size _ _ (by omega)]
    omega
  have hsplit : (∑ j, (q j-2)) + Fintype.card J = m := by
    calc
      _ = (∑ j, (q j-2)) + ∑ _j : J, (1:ℕ) := by simp
      _ = m := by
        unfold m
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        have := P.qbig j
        omega
  rw [he]
  unfold K
  rw [P.special_eq,sum_union P.disall,hroot,sum_biUnion P.pairall,sum_congr rfl
    (fun j _ => hpart j)]
  have hprod : (Fintype.card J -1)*m + m = Fintype.card J*m := by
    conv_lhs => rhs; rw [← one_mul m]
    rw [← add_mul,Nat.sub_add_cancel (by have := P.dim;omega)]
  change _ = Fintype.card I + (Fintype.card J*m - Fintype.card J)
  omega

end Layout
end Primrose.ProductRows
