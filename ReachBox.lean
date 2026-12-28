module

public import CyclicBox

@[expose] public section

/-!
# Realizing a prescribed sequence of low intervals, a high list and a final list

All selections here are from finite lists on original named rows. Intermediate
lemmas allow arbitrary finite index sets and arbitrary finite abelian labels.
-/

namespace Primrose.Cyclic
open Finset

section Group
variable {I V : Type} [DecidableEq I] [AddCommGroup V]
variable {R : I → Finset V} {T : Finset I} {i j : I} {v : V}

lemma reach_erase (hi : i ∈ T) :
    reach R T v ↔ ∃ x, reach R (T.erase i) x ∧ ∃ y ∈ R i, x+y = v := by
  constructor
  · rintro ⟨f,hf,eq⟩
    refine ⟨_,⟨f, (fun j hj => hf _ (mem_of_mem_erase hj)),rfl⟩,f i,hf i hi,?_⟩
    exact (sum_erase_add T f hi).trans eq
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact Pivot.restore hi hx hy

lemma two_erase (T : Finset I) (i j : I) :
    (T.erase i).erase j = (T.erase j).erase i := by
  ext k
  simp only [mem_erase,and_left_comm]

variable [Fintype V] [DecidableEq V]

/-- If every change preserving the previous reachable set was already
available in that row, appending its reflected complement gives saturation. -/
theorem append_complement {S : Finset V} {L : V}
    (hi : i ∈ T) (last : R i = finalRow L S)
    (total : ∀ x, reach R (T.erase i) x ↔ x ∈ S)
    (maximal : ∀ j ∈ T.erase i, ∀ u : V,
       (∀ x, reach R ((T.erase i).erase j) x → x+u ∈ S) → u ∈ R j) :
    saturated R T L := by
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,he⟩ := (reach_erase hi).mp h
    rw [last,final_mem,← he,add_sub_cancel_right] at hy
    exact hy ((total _).mp hx)
  · intro j hj u hu
    by_cases hji : j=i
    · subst j
      rw [last,final_mem] at hu
      exact (total _).mpr (not_not.mp hu)
    have hm := mem_erase.mpr ⟨hji,hj⟩
    have hin := mem_erase.mpr ⟨Ne.symm hji,hi⟩
    by_contra hn
    apply hu
    apply maximal j hm u
    intro x hx
    by_contra hmiss
    apply hn
    rw [two_erase] at hx
    have hallow : L - (x+u) ∈ R i := by
      rwa [last,final_mem,sub_sub_cancel]
    rw [show L-u=x+(L-(x+u)) by abel]
    exact Pivot.restore hin hx hallow
end Group

section Cyclic
variable {I : Type} [DecidableEq I] {m : ℕ} [NeZero m]
variable {R : I → Finset (ZMod m)} {T : Finset I} {W : I → ℕ}

/-- Exactly the interval of total width can be reached. A zero width
on any of the rows is allowed and gives the singleton list. -/
lemma low_reach (h : ∀ i ∈ T, R i = low m (W i))
    (ht : (∑ i ∈ T, W i) < m) (v : ZMod m) :
    reach R T v ↔ v ∈ low m (∑ i ∈ T, W i) := by
  induction T using Finset.induction_on generalizing v with
  | empty =>
    simp [reach,in_low]
    exact eq_comm
  | @insert i T hi ih =>
    have hz := h i (mem_insert_self ..)
    have hrest : ∀ j ∈ T, R j = low m (W j) :=
      fun j hj => h j (mem_insert_of_mem hj)
    rw [sum_insert hi,add_comm] at ht
    rw [reach_erase (mem_insert_self i T),erase_insert hi,hz,sum_insert hi,add_comm (W i)]
    rw [split_low ht]
    simp only [ih hrest (by omega)]

/-- All the group-level ingredients of the two-last-row construction. -/
structure Profile (m w : ℕ) [NeZero m] where
  B : Finset (ZMod m)
  S : Finset (ZMod m)
  small : w + 1 < m
  sum : ∀ z : ZMod m, z ∈ S ↔ ∃ x ∈ low m w, ∃ y ∈ B, x+y = z
  lowStep : ∀ z, (∀ x ∈ low m w, z+x ∈ S) ↔ z ∈ B
  highStep : ∀ z, (∀ y ∈ B, z+y ∈ S) ↔ z ∈ low m w
  cap : ∀ z ∈ S, z.val + 2 < m
  zero : (0 : ZMod m) ∈ B
  oneMore : 1 < B.card
  gen : AddSubgroup.closure (B : Set (ZMod m)) = ⊤

namespace Profile
variable {w : ℕ} (P : Profile m w)
variable {i j : I}

/-- High row i and all low rows on T give the desired reachable set. -/
lemma reach_core (hi : i ∈ T) (hb : R i = P.B)
    (hl : ∀ j ∈ T.erase i, R j = low m (W j))
    (hw : (∑ j ∈ T.erase i, W j) = w) (z : ZMod m) :
    reach R T z ↔ z ∈ P.S := by
  have hs := P.small
  rw [reach_erase hi, hb, P.sum]
  simp only [low_reach hl (by omega),hw]

lemma maximal_core (hi : i ∈ T) (hb : R i = P.B)
    (hl : ∀ j ∈ T.erase i, R j = low m (W j))
    (hw : (∑ j ∈ T.erase i, W j) = w) :
    ∀ j ∈ T, ∀ u : ZMod m,
    (∀ x, reach R (T.erase j) x → x+u ∈ P.S) → u ∈ R j := by
  intro j hj u h
  have hs := P.small
  by_cases he : j=i
  · subst j
    rw [hb,← P.lowStep]
    intro x hx
    rw [add_comm]
    apply h
    rw [low_reach hl (by omega),hw]
    exact hx
  · have hj' : j ∈ T.erase i := mem_erase.mpr ⟨he,hj⟩
    have hin : i ∈ T.erase j := mem_erase.mpr ⟨Ne.symm he,hi⟩
    let c := ∑ k ∈ (T.erase i).erase j, W k
    have hwidth : W j + c = w := (add_sum_erase _ W hj').trans hw
    have hrest : ∀ k ∈ (T.erase i).erase j, R k = low m (W k) :=
      fun k hk => hl k (mem_of_mem_erase hk)
    rw [hl j hj']
    apply (low_erosion (u:=W j) (v:=c) (by omega) u).mp
    intro x hx
    rw [hwidth,← P.highStep]
    intro y hy
    have hrx : reach R ((T.erase i).erase j) x :=
      (low_reach hrest (by change c < m;omega) x).mpr hx
    rw [two_erase] at hrx
    rw [show u+x+y=x+y+u by ac_rfl]
    exact h _ (Pivot.restore hin hrx (hb.symm ▸ hy))

theorem saturated_rows {c : I} (hc : c ∈ T) (hi : i ∈ T.erase c)
    (hb : R i = P.B) (hl : ∀ j ∈ (T.erase c).erase i, R j = low m (W j))
    (hw : (∑ j ∈ (T.erase c).erase i, W j) = w)
    (hC : R c = finalRow (-1) P.S) : saturated R T (-1) :=
  append_complement hc hC (P.reach_core hi hb hl hw) (P.maximal_core hi hb hl hw)

end Profile
end Cyclic

end Primrose.Cyclic
