module

public import Theorem2

@[expose] public section

/-!
# Which legal histories admit signed margins in the four-choice construction?

For a forced special row, off means 0 or a, on means g_i or g_i+b.
The detector for mixed modes is the sum of the two corresponding coordinate
functionals of the frame basis. No quotient choice or extension theorem
for previously pinned edges is used.
-/

namespace Primrose.Strategic.Frame
open Finset Ten Module

variable {I V : Type} [DecidableEq I] [AddCommGroup V] [Module (ZMod 2) V]
    [DecidableEq V] [Fintype I] (F : Frame I V)

def off (i : I) : Finset V := if i ∈ F.rows then {0,F.a} else {0}
def on (i : I) : Finset V := if i ∈ F.rows then {F.g i,F.g i+F.b} else {0}
def sameMode (T : Finset I) (f : I → V) : Prop :=
  (∀ i ∈ T, f i ∈ F.off i) ∨ (∀ i ∈ T, f i ∈ F.on i)

omit [Fintype I] in
lemma both (i : I) : F.allow i = F.off i ∪ F.on i := by
  ext v
  by_cases h : i ∈ F.rows <;> simp [off,on,allow,h]
  tauto

omit [Fintype I] [DecidableEq I] [DecidableEq V] in
lemma b_nonzero : F.b ≠ 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < F.rows.card by have := F.many;omega)
  obtain ⟨c,_,_,h,_⟩ := F.test_b hi
  intro he
  simp [he] at h

omit [Fintype I] in
lemma off_size {i : I} (h : i ∈ F.rows) : (F.off i).card = 2 := by
  rw [off,ite_eq_left h,card_pair F.a_ne_zero.symm]

omit [Fintype I] in
lemma on_size {i : I} (h : i ∈ F.rows) : (F.on i).card = 2 := by
  have ne : F.g i ≠ F.g i + F.b :=
    fun e => F.b_nonzero (add_left_cancel (e.symm.trans (add_zero _).symm))
  rw [on,ite_eq_left h,card_pair ne]

omit [Fintype I] in
lemma separated {i : I} (h : i ∈ F.rows) : Disjoint (F.off i) (F.on i) := by
  have hc := card_union_add_card_inter (F.off i) (F.on i)
  rw [← F.both i,F.size h,F.off_size h,F.on_size h] at hc
  rw [disjoint_iff_inter_eq_empty,← card_eq_zero];omega

variable {T : Finset I} {f : I → V}

/-- A single remaining special row supplies both heights. -/
theorem heights (hs : T.card < F.rows.card) :
    F.a ∈ generated F.allow (univ \ T) ∧ F.b ∈ generated F.allow (univ \ T) := by
  obtain ⟨i,hi,hout⟩ := exists_mem_notMem_of_card_lt_card hs
  have inc : ∀ x ∈ F.allow i, x ∈ generated F.allow (univ \ T) :=
    fun _ hx => AddSubgroup.subset_closure
      (k:={x | ∃ j ∈ univ \ T, x ∈ F.allow j})
      ⟨i,mem_sdiff.mpr ⟨mem_univ _,hout⟩,hx⟩
  obtain ⟨ha,hg,hb⟩ := F.options hi
  exact ⟨inc _ ha,by simpa only [← add_assoc,ZModModule.add_self,zero_add]
      using (generated F.allow (univ \ T)).add_mem (inc _ hg) (inc _ hb)⟩

/-- A uniform choice of either mode passes the subgroup condition. -/
lemma uniform_good (hs : T.card < F.rows.card) (h : F.sameMode T f) :
    F.goal - ∑ i ∈ T, f i ∈ generated F.allow (univ \ T) := by
  let H := generated F.allow (univ \ T)
  obtain ⟨ha,hb⟩ := F.heights hs
  refine H.sub_mem (H.add_mem hb ha) ?_
  rcases h with h|h
  · refine H.sum_mem fun i hi => ?_
    by_cases he : i ∈ F.rows
    · have h₀ := h i hi
      simp only [off,ite_eq_left he,mem_insert,mem_singleton] at h₀
      rcases h₀ with h₀|h₀
      · rw [h₀]; exact H.zero_mem
      · rwa [h₀]
    · have hx : f i = 0 := by simpa [off,he] using h i hi
      rw [hx];exact H.zero_mem
  · have hremain : ∑ i ∈ F.rows \ T, F.g i ∈ H := by
      apply H.sum_mem
      intro i hi
      obtain ⟨hr,ht⟩ := mem_sdiff.mp hi
      exact AddSubgroup.subset_closure (k:={x | ∃ j ∈ univ \ T, x ∈ F.allow j})
        ⟨i,mem_sdiff.mpr ⟨mem_univ _,ht⟩,(F.options hr).2.1⟩
    have hfirst : ∑ i ∈ T, (if i ∈ F.rows then F.g i else 0) ∈ H := by
      rw [sum_ite_mem, inter_comm]
      have he := sum_inter_add_sum_sdiff F.rows T F.g
      rw [eq_sub_of_add_eq he]
      exact H.sub_mem hb hremain
    have hrest : ∑ i ∈ T, (f i - (if i ∈ F.rows then F.g i else 0)) ∈ H := by
      apply H.sum_mem
      intro i hi
      by_cases hm : i ∈ F.rows
      · have h₀ := h i hi
        simp only [on,ite_eq_left hm,mem_insert,mem_singleton] at h₀
        rcases h₀ with h₀|h₀
        · rw [h₀,ite_eq_left hm,sub_self];exact H.zero_mem
        · rw [h₀,ite_eq_left hm,add_sub_cancel_left]; exact hb
      · have hx : f i = 0 := by simpa [on,hm] using h i hi
        rw [hx,ite_eq_right hm,sub_self];exact H.zero_mem
    rw [sum_sub_distrib] at hrest
    simpa only [sub_add_cancel] using H.add_mem hrest hfirst

/-- Only the two designated rows contribute to this binary test. -/
lemma different_bad {i j : I} (hi : i ∈ T) (hj : j ∈ T)
    (hi' : i ∈ F.rows) (hj' : j ∈ F.rows) (ne : i ≠ j)
    (hf : ∀ l ∈ T, f l ∈ F.allow l)
    (hoff : f i ∈ F.off i) (hon : f j ∈ F.on j) :
    F.goal - ∑ l ∈ T, f l ∉ generated F.allow (univ \ T) := by
  obtain ⟨c,ca,_,cb,cz⟩ := F.test_b hi'
  obtain ⟨d,da,dj,db,dz⟩ := F.test_b hj'
  let P := c+d
  have pa : P F.a=0 := by simp [P,ca,da]
  have pb : P F.b=0 := by simp [P,cb,db,ZModModule.add_self]
  have pg : P (F.g j)=1 := by simp [P,cz j hj' ne.symm,dj]
  have vanishes (l : I) (hl : l ≠ i) (hl' : l ≠ j) {v : V} (hv : v ∈ F.allow l) :
      P v=0 := by
    rcases F.cases_allow hv with h|⟨hl₀,h|h|h⟩
    · rw [h,map_zero]
    · rwa [h]
    · simp [h,P,cz _ hl₀ hl,dz _ hl₀ hl']
    · rw [h,map_add,pb,add_zero]
      simp [P,cz _ hl₀ hl,dz _ hl₀ hl']
  have hker : generated F.allow (univ \ T) ≤ P.toAddMonoidHom.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro v ⟨l,hl,hm⟩
    have h := (mem_sdiff.mp hl).2
    exact vanishes l (fun e => h (e.symm ▸ hi)) (fun e => h (e.symm ▸ hj)) hm
  have ha : P (f i) = 0 := by
    simp only [off,ite_eq_left hi',mem_insert,mem_singleton] at hoff
    rcases hoff with h|h <;> simp [h,pa]
  have ht : P (f j) = 1 := by
    simp only [on,ite_eq_left hj',mem_insert,mem_singleton] at hon
    rcases hon with h|h <;> simp [h,pg,pb]
  have other : ∀ l ∈ T, l ≠ j → P (f l) = 0 := by
    intro l hl hne
    by_cases e : l=i
    · rwa [e]
    exact vanishes _ e hne (hf l hl)
  intro h
  have eq : P (F.goal - ∑ l ∈ T,f l) = 0 := hker h
  rw [map_sub,map_sum,sum_eq_single_of_mem j hj other,ht,goal,map_add,pa,pb,
    zero_add,zero_sub,neg_eq_zero] at eq
  exact one_ne_zero eq

theorem uniform_iff (hs : T.card < F.rows.card) (hf : ∀ i ∈ T, f i ∈ F.allow i) :
    (F.goal - ∑ i ∈ T, f i ∈ generated F.allow (univ \ T)) ↔ F.sameMode T f := by
  refine ⟨?_, F.uniform_good hs⟩
  intro hsum
  by_contra hn
  have offFail : ¬∀ i ∈ T, f i ∈ F.off i := fun h => hn (Or.inl h)
  have onFail : ¬∀ i ∈ T, f i ∈ F.on i := fun h => hn (Or.inr h)
  obtain ⟨i,ho⟩ := not_forall.mp onFail
  obtain ⟨j,hf'⟩ := not_forall.mp offFail
  obtain ⟨hi,hio⟩ := not_imp.mp ho
  obtain ⟨hj,hjo⟩ := not_imp.mp hf'
  have h₁ := hf i hi
  have h₂ := hf j hj
  rw [F.both] at h₁ h₂
  have ha := (mem_union.mp h₁).resolve_right hio
  have hb := (mem_union.mp h₂).resolve_left hjo
  have hi' : i ∈ F.rows := by
    by_contra e
    have := hf i hi
    simp [allow,on,e] at this hio
    contradiction
  have hj' : j ∈ F.rows := by
    by_contra e
    have := hf j hj
    simp [allow,off,e] at this hjo
    contradiction
  have ne : i ≠ j := by rintro rfl;exact hjo ha
  exact F.different_bad hi hj hi' hj' ne hf ha hb hsum

end Primrose.Strategic.Frame
