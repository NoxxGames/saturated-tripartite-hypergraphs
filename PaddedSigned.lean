module

public import HostCharge

@[expose] public section

/-! Signed sufficiency with copied physical vertices. We only use that after
deleting pinned rows/columns/symbols, few group labels are absent. Every
surviving physical copy, even on a repeated label, is checked. -/

namespace Primrose
open Finset Ten SignedPart
namespace PadInt

variable {I G W : Type} [DecidableEq I] [Fintype I] [Fintype G] [DecidableEq G]
  [AddCommGroup G] [AddCommGroup W] {p r : ℕ}
  {a c w : I → G} {S : I → Finset G} {T : Finset I} {y z : I → I}
  {f g h : I → W}

def absent (a : I → G) (T : Finset I) := univ \ (univ \ T).image a

omit [AddCommGroup G] in
theorem choose_reps (a : I → G) (T : Finset I) [Nonempty I] :
    ∃ i : G → I, ∀ x ∉ absent a T, i x ∉ T ∧ a (i x) = x := by
  classical
  have h : ∀ x : G, ∃ i : I, x ∉ absent a T → i ∉ T ∧ a i = x := by
    intro x
    by_cases hm : x ∈ (univ \ T).image a
    · obtain ⟨i,hi,he⟩ := mem_image.mp hm
      exact ⟨i,fun _ => ⟨(mem_sdiff.mp hi).2,he⟩⟩
    · exact ⟨Classical.arbitrary I,fun hn => (hn (mem_sdiff.mpr ⟨mem_univ _,hm⟩)).elim⟩
  choose i hi using h
  exact ⟨i,hi⟩

omit [AddCommGroup G] in
theorem count_absent (card : Fintype.card I = Fintype.card G + p)
    (ha : Host.copies a r) (T : Finset I) : (absent a T).card + p ≤ T.card+r := by
  obtain ⟨B,hB,hI⟩ := ha.2
  have h₀ : univ \ (T ∪ B) ⊆ (univ \ T : Finset I) :=
    fun _ h => mem_sdiff.mpr ⟨mem_univ _,fun t => (mem_sdiff.mp h).2 (mem_union_left _ t)⟩
  have h₁ : Set.InjOn a (↑(univ \ (T ∪ B)) : Set I) := by
    refine hI.mono ?_
    exact fun _ h => mem_sdiff.mpr ⟨mem_univ _,fun t => (mem_sdiff.mp h).2 (mem_union_right _ t)⟩
  have h := card_le_card (image_mono a h₀)
  rw [card_image_of_injOn h₁,card_univ_sdiff] at h
  have ht := card_union_le T B
  unfold absent
  rw [card_univ_sdiff]
  have := card_le_univ ((univ \ T).image a)
  omega

theorem padded_regularity (card : Fintype.card I = Fintype.card G + p)
    (ha : Host.copies a (p+1)) (hc : Host.copies c p) (hw : Host.copies w p)
    (h0 : ∀ i, 0 ∈ S i) (room : 4*(T.card+1)<Fintype.card G)
    (L : Laws (live (Host.chart a c w S) T y z) f g h) :
    ∃ (D : G →+ W) (q v : W), (∀ i ∉ T, f i = q + D (a i)) ∧
      (∀ j ∉ T.image y, g j = v + D (c j)) ∧
      (∀ k ∉ T.image z, h k = q + v + D (w k)) ∧ generated S (univ \ T) ≤ D.ker := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let A := absent a T
  let B := absent c (T.image y)
  let C := absent w (T.image z)
  have hA : A.card + p ≤ T.card+(p+1) := count_absent card ha _
  have hB : B.card + p ≤ T.card+p :=
    (count_absent card hc _).trans (Nat.add_le_add_right card_image_le _)
  have hC : C.card + p ≤ T.card+p :=
    (count_absent card hw _).trans (Nat.add_le_add_right card_image_le _)
  obtain ⟨i,hi⟩ := choose_reps a T
  obtain ⟨j,hj⟩ := choose_reps c (T.image y)
  obtain ⟨k,hk⟩ := choose_reps w (T.image z)
  have agree : ∀ x ∉ A, ∀ b ∉ B, x+b ∉ C → ¬ Damage.empty x b (x+b) →
      f (i x) + g (j b) = h (k (x+b)) := by
    intro x hx b hb he _
    refine L (i x) (j b) (k (x+b)) ⟨(hi _ hx).1,(hj _ hb).1,(hk _ he).1,?_⟩
    rw [Host.chart,(hi _ hx).2,(hj _ hb).2,(hk _ he).2,add_sub_cancel_right,sub_self]
    exact h0 _
  obtain ⟨D,q,v,fr,gc,hs⟩ := lemma4 (A:=A) (B:=B) (C:=C) (f:=fun x => f (i x))
    (g:=fun b => g (j b)) (h:=fun s => h (k s)) Damage.zero_budget
    (by omega) (by omega) (by omega) (by omega) agree
  have actual_row (i' : I) (hx : i' ∉ T) (δ : G) (hd : δ ∈ S i') :
      f i' = q + D (a i') + D δ := by
    obtain ⟨b,hb,he⟩ := ((Most.outside B).both
      ((Most.outside C).via (Equiv.addLeft (a i'+δ)))).pick (by omega)
    let s := a i'+δ+b
    have legal : Host.chart a c w S i' (j b) (k s) := by
      rw [Host.chart, (hj _ hb).2,(hk s he).2]
      rwa [show s-b-a i' = δ by unfold s; abel]
    have h₁ := L i' (j b) (k s) ⟨hx,(hj _ hb).1,(hk s he).1,legal⟩
    rw [gc _ hb,hs s he] at h₁
    calc
      _ = f i' + (v+D b) - (v+D b) := by abel
      _ = _ := by rw [h₁]; unfold s;rw [map_add,map_add];abel
  have row (l : I) (hl : l ∉ T) : f l = q + D (a l) := by
    simpa only [map_zero,add_zero] using actual_row l hl 0 (h0 l)
  refine ⟨D,q,v,row,?_,?_,(AddSubgroup.closure_le _).mpr ?_⟩
  · intro l hl
    obtain ⟨x,hx,he⟩ := ((Most.outside A).both
      ((Most.outside C).via (Equiv.addRight (c l)))).pick (by omega)
    have le : Host.chart a c w S (i x) l (k (x+c l)) := by
      rw [Host.chart,(hi _ hx).2,(hk (x+c l) he).2,add_sub_cancel_right,sub_self]
      exact h0 _
    have h₁ := L (i x) l (k (x+c l)) ⟨(hi _ hx).1,hl,(hk _ he).1,le⟩
    rw [fr x hx,hs (x+c l) he,map_add] at h₁
    exact add_left_cancel (a:=q+D x) (h₁.trans (by abel))
  · intro l hl
    obtain ⟨x,hx,he⟩ := ((Most.outside A).both
      ((Most.outside B).via (Equiv.subLeft (w l)))).pick (by omega)
    have le : Host.chart a c w S (i x) (j (w l-x)) l := by
      rw [Host.chart,(hi _ hx).2,(hj (w l-x) he).2,sub_sub_cancel,sub_self]
      exact h0 _
    have h₁ := L (i x) (j (w l-x)) l ⟨(hi _ hx).1,(hj _ he).1,hl,le⟩
    rw [fr x hx,gc (w l-x) he,map_sub] at h₁
    exact h₁.symm.trans (by abel)
  · rintro δ ⟨l,hl,hδ⟩
    have hn := (mem_sdiff.mp hl).2
    have he := actual_row l hn δ hδ
    rw [row _ hn] at he
    exact AddMonoidHom.mem_ker.mpr (add_left_cancel ((add_zero _).trans he).symm)

end PadInt

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] [AddCommGroup G]
  {a c w : I → G} {S : I → Finset G} {T : Finset I} {y z : I → I} {p : ℕ}

/-- Signed equivalence in Theorem 11's enlarged board. All sums count
actual physical vertices, including repeated labels. -/
theorem padded_signed_iff (card : Fintype.card I = Fintype.card G + p)
    (ha : Host.copies a (p+1)) (hc : Host.copies c p) (hw : Host.copies w p)
    (h0 : ∀ i, 0 ∈ S i) (hleg : Host.legal (Host.chart a c w S) T y z)
    (room : 4*(T.card+1)<Fintype.card G) :
    Host.signed (Host.chart a c w S) T y z ↔
      Host.charge a c w - (∑ i ∈ T, (w (z i) - c (y i) - a i)) ∈ generated S (univ \ T) := by
  refine ⟨padded_necessary hleg,fun hcharge => ?_⟩
  apply PadInt.via_quotient
  intro W inst f g h L
  obtain ⟨D,q,v,fr,gc,hs,hker⟩ := PadInt.padded_regularity card ha hc hw h0 room L
  have hd : D (Host.charge a c w - ∑ i ∈ T, (w (z i)-c (y i)-a i)) = 0 :=
    AddMonoidHom.mem_ker.mp (hker hcharge)
  rw [← PadInt.charge hleg,map_sub,map_sub,map_sum,map_sum,map_sum] at hd
  rw [sum_congr rfl (fun i hi => fr i (mem_sdiff.mp hi).2),
      sum_congr rfl (fun j hj => gc j (mem_sdiff.mp hj).2),
      sum_congr rfl (fun k hk => hs k (mem_sdiff.mp hk).2)]
  simp only [sum_add_distrib,sum_const,card_univ_sdiff,card_image_of_injOn hleg.1,
    card_image_of_injOn hleg.2.1]
  rw [← neg_eq_zero]
  convert hd using 1
  abel

theorem padded_signed (card : Fintype.card I = Fintype.card G + p)
    (ha : Host.copies a (p+1)) (hc : Host.copies c p) (hw : Host.copies w p)
    (h0 : ∀ i, 0 ∈ S i) (hleg : Host.legal (Host.chart a c w S) T y z)
    (room : 4*(T.card+1)<Fintype.card G)
    (full : generated S (univ \ T) = ⊤) : Host.signed (Host.chart a c w S) T y z := by
  apply (padded_signed_iff card ha hc hw h0 hleg room).mpr
  rw [full];trivial

end Primrose
