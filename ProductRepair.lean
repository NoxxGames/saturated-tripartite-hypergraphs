module

public import ProductAxes

@[expose] public section

/-! Saturation for the interval and axis-union rows, including split intervals. -/
namespace Primrose.ProductRows
open Finset Ten

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
variable {q : J → ℕ} [∀ j, NeZero (q j)]

/-- A layout on arbitrary physical row names. -/
structure Layout (I J : Type) [DecidableEq I] [DecidableEq J] [Fintype J]
    (q : J → ℕ) [∀ j, NeZero (q j)] (l : ℕ) (S : I → Finset (Grid q)) where
  roots : Finset I
  part : J → Finset I
  W : I → ℕ
  dim : 2 ≤ Fintype.card J
  pos : 1 ≤ l
  cap : ∀ j, l+2 ≤ q j
  rootSize : roots.card = Fintype.card J - 1
  size : ∀ j, (part j).card = l
  dis : ∀ j, Disjoint roots (part j)
  pairwise : ∀ j j', j ≠ j' → Disjoint (part j) (part j')
  widths : ∀ j, (∑ i ∈ part j, W i) = q j-2
  positive : ∀ j, ∀ i ∈ part j, 0 < W i
  top : ∀ i ∈ roots, S i = axes q
  low : ∀ j, ∀ i ∈ part j, S i = segment q j (W i)
  rest : ∀ i ∉ roots, (∀ j, i ∉ part j) → S i = {0}

variable {S : I → Finset (Grid q)} {l : ℕ}

namespace Layout
variable (P : Layout I J q l S)
include P

omit [Fintype I] in
lemma zero (i : I) : (0 : Grid q) ∈ S i := by
  by_cases hr : i ∈ P.roots
  · rw [P.top _ hr];exact mem_insert_self _ _
  by_cases hp : ∃ j, i ∈ P.part j
  · obtain ⟨j,hj⟩ := hp
    rw [P.low _ _ hj];exact seg_zero _ _
  · rw [P.rest i hr (fun j h => hp ⟨j,h⟩)]
    exact mem_singleton_self _

omit [Fintype I] in
lemma qbig (j : J) : 3 ≤ q j := by
  have := P.pos
  have h := P.cap j
  omega

omit [Fintype I] in
lemma bound {j : J} {i : I} (hi : i ∈ P.part j) : P.W i ≤ q j-2 := by
  rw [← P.widths j]
  exact single_le_sum (fun _ _ => Nat.zero_le _) hi

omit [Fintype I] in
lemma origin {j : J} (i : I) (hi : i ∉ P.roots) (hp : i ∉ P.part j)
    (x : Grid q) (hx : x ∈ S i) : x j = 0 := by
  by_cases h : ∃ k, i ∈ P.part k
  · obtain ⟨k,hk⟩ := h
    rw [P.low _ _ hk] at hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact other (show j ≠ k from fun h => hp (h.symm ▸ hk)) z
  · rw [P.rest i hi (fun j hj => h ⟨j,hj⟩),mem_singleton] at hx
    rw [hx]; rfl

omit [Fintype I] in
lemma coeff (j : J) {i : I} (hi : i ∈ P.part j) {x : Grid q} (hx : x ∈ S i) :
    x j ∈ Cyclic.low (q j) (P.W i) := by
  rw [P.low _ _ hi] at hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  rwa [own]

omit [Fintype I] in
lemma at_coordinate (j : J) (f : I → Grid q) (h : ∀ i ∈ P.part j, f i ∈ S i) :
    (∑ i ∈ P.part j, f i) j ≠ -1 := by
  have hn := P.qbig j
  have hw := P.widths j
  have hr : reach (fun i => Cyclic.low (q j) (P.W i)) (P.part j)
      ((∑ i ∈ P.part j, f i) j) := by
    refine ⟨fun i => f i j,fun _ hi => P.coeff j hi (h _ hi),?_⟩
    rw [Finset.sum_apply (M:=fun k => ZMod (q k)) j (P.part j) f]
  have he := (Cyclic.low_reach (W:=P.W) (fun _ _ => rfl) (by omega) _).mp hr
  rw [hw,Cyclic.in_low] at he
  intro bad
  rw [bad,Cyclic.minus_one (by omega)] at he
  omega

lemma no : ¬ reach S univ (missing q) := by
  rintro ⟨f,hf,he⟩
  obtain ⟨j,hj⟩ := untouched (q:=q) (R:=P.roots) (by have := P.rootSize;have := P.dim;omega)
    f (fun i hi => (P.top _ hi) ▸ hf i (mem_univ _))
  have ht : (∑ i ∈ P.roots ∪ P.part j, f i j) = ∑ i, f i j := by
    apply sum_subset (subset_univ _)
    intro i _ hn
    have h := not_or.mp (mt mem_union.mpr hn)
    exact P.origin i h.1 h.2 _ (hf _ (mem_univ _))
  have e := congrFun he j
  rw [Finset.sum_apply (M:=fun k => ZMod (q k)) j univ f,← ht,
      sum_union (P.dis j)] at e
  rw [Finset.sum_apply (M:=fun k => ZMod (q k)) j P.roots f] at hj
  rw [hj,zero_add] at e
  apply P.at_coordinate j f (fun i _ => hf i (mem_univ _))
  rw [Finset.sum_apply (M:=fun k => ZMod (q k)) j (P.part j) f]
  exact e

omit [Fintype I] in
lemma coord_missing {i : I} (u : Grid q) (hu : u ∉ S i) :
    ∃ j : J, u j ≠ 0 ∧ (i ∈ P.part j → P.W i < (u j).val) := by
  have hn : ∃ j : J, u j ≠ 0 := by
    by_contra! hh
    exact hu ((show u=0 by funext j;exact hh j).symm ▸ P.zero i)
  obtain ⟨j,hj⟩ := hn
  by_cases hi : i ∈ P.part j
  · by_cases h : ∃ k : J, k ≠ j ∧ u k ≠ 0
    · obtain ⟨k,hk,hku⟩ := h
      exact ⟨k,hku,fun h' => (disjoint_left.mp (P.pairwise k j hk) h' hi).elim⟩
    refine ⟨j,hj,fun _ => ?_⟩
    by_contra! hk
    apply hu
    rw [P.low _ _ hi]
    exact mem_image.mpr ⟨_,(Cyclic.in_low _).mpr hk,
      (axis_of_single u j (fun k he => not_ne_iff.mp (fun h' => h ⟨k,he,h'⟩))).symm⟩
  · exact ⟨j,hj,fun h => (hi h).elim⟩

/- Fill the deficit at a nonzero coordinate, even when the missing row
is one of its ordinary interval summands. -/
omit [Fintype I] in
lemma fillPart {i : I} (u : Grid q) (j : J) (hu : u j ≠ 0)
    (hh : i ∈ P.part j → P.W i < (u j).val) :
    reach S ((P.part j).erase i) (axis q j ((missing q - u) j)) := by
  have hq := P.qbig j
  have eq := P.widths j
  have val := ZMod.val_lt (u j)
  have hn : 0 < (u j).val := by
    have h := mt (ZMod.val_eq_zero _).mp hu
    omega
  have le : (u j).val ≤ (-1 : ZMod (q j)).val := by
    rw [Cyclic.minus_one (by omega)]
    omega
  have hsum : (∑ k ∈ (P.part j).erase i, P.W k) ≤ q j - 2 ∧
      q j - 1 - (u j).val ≤ ∑ k ∈ (P.part j).erase i, P.W k := by
    by_cases hi : i ∈ P.part j
    · have h := sum_erase_add (P.part j) P.W hi
      have h' := hh hi
      omega
    · rw [erase_eq_of_notMem hi,eq];omega
  apply cover_segment j P.W (fun _ h => P.low _ _ (mem_of_mem_erase h)) (by omega)
  rw [Cyclic.in_low,Pi.sub_apply,missing,ZMod.val_sub le,Cyclic.minus_one (by omega)]
  omega

omit [Fintype I] in
lemma pad {U T : Finset I} (h : U ⊆ T) {v : Grid q} (r : reach S U v) : reach S T v := by
  have ht := Pivot.combine disjoint_sdiff r
    (show reach S (T \ U) 0 from Pivot.zero_choice (fun i _ => P.zero i))
  rwa [union_sdiff_of_subset h,add_zero] at ht

lemma repair_ordinary {i : I} (hi : i ∉ P.roots) (u : Grid q) (hu : u ∉ S i) :
    reach S (univ.erase i) (missing q - u) := by
  obtain ⟨j,hj,he⟩ := P.coord_missing u hu
  have hpart := P.fillPart u j hj he
  have hr := cover_on_axes P.top (univ.erase j) (missing q-u) (by
    rw [card_erase_of_mem (mem_univ _),card_univ,P.rootSize])
  have hsum := Pivot.combine ((P.dis j).mono_right (erase_subset _ _)) hr hpart
  rw [sum_erase_add _ (fun j => axis q j ((missing q-u) j)) (mem_univ j),expand] at hsum
  exact P.pad (subset_erase.mpr ⟨subset_univ _,fun h => (mem_union.mp h).elim hi
      (notMem_erase _ _)⟩) hsum

lemma repair_root {i : I} (hi : i ∈ P.roots) (u : Grid q) (hu : u ∉ S i) :
    reach S (univ.erase i) (missing q - u) := by
  rw [P.top i hi] at hu
  obtain ⟨j,k,hjk,hj,hk⟩ := miss_axes hu
  let v := missing q - u
  have hJ := P.fillPart (i:=i) u j hj (fun h => (disjoint_left.mp (P.dis j) hi h).elim)
  have hK := P.fillPart (i:=i) u k hk (fun h => (disjoint_left.mp (P.dis k) hi h).elim)
  let T := (univ : Finset J).erase k
  have hmem : j ∈ T := mem_erase.mpr ⟨hjk,mem_univ _⟩
  have hl := cover_on_axes (S:=S) (R:=P.roots.erase i)
    (fun l h => P.top l (mem_of_mem_erase h)) (T.erase j) v (by
      rw [card_erase_of_mem hmem,card_erase_of_mem (mem_univ _),card_univ,
        card_erase_of_mem hi,P.rootSize])
  have hs := Pivot.combine ((P.dis j).mono (erase_subset i _) (erase_subset i _)) hl hJ
  have hs' := Pivot.combine (disjoint_union_left.mpr
    ⟨(P.dis k).mono (erase_subset i _) (erase_subset i _),
      (P.pairwise j k hjk).mono (erase_subset i _) (erase_subset i _)⟩) hs hK
  change reach _ _ (((∑ z ∈ T.erase j, axis q z (v z)) + axis q j (v j)) + axis q k (v k)) at hs'
  rw [sum_erase_add _ (fun z => axis q z (v z)) hmem] at hs'
  unfold T at hs'
  rw [sum_erase_add _ (fun z => axis q z (v z)) (mem_univ k),expand] at hs'
  exact P.pad (subset_erase.mpr ⟨subset_univ _,by simp⟩) hs'

theorem sat : saturated S univ (missing q) := by
  refine ⟨P.no,?_⟩
  intro i _ u hu
  by_cases hi : i ∈ P.roots
  · exact P.repair_root hi u hu
  · exact P.repair_ordinary hi u hu

end Layout

end Primrose.ProductRows
