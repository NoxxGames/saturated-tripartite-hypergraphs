module

public import Small

@[expose] public section

namespace Primrose
open Finset
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
variable {A B : Finset V}

theorem xcancel (a b : V) : a + (a+b) = b := by
  rw [← add_assoc, ZModModule.add_self, zero_add]

theorem xcancel' (a b : V) : a + b + b = a := by
  rw [add_assoc, ZModModule.add_self, add_zero]

theorem binary_eq_zero {a b : V} (h : a+b = 0) : a = b :=
  add_right_cancel (h.trans (ZModModule.add_self b).symm)

/-- A collision of distinct B labels in one A-plane coset would fill
    that coset. If B has at most four points, it cannot be maximal on
    both sides of the pair in this case. -/
theorem no_collision (h0 : 0 ∈ A) (h3 : A.card = 3) (hc : B.card ≤ 4)
    (ma : MaxLeft A B) (mb : MaxLeft B A)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) (hd : u+v ∈ lin A) : u = v := by
  classical
  by_contra hne
  obtain ⟨h,hh,hm,gap⟩ := plane_gap h0 h3
  have cover : ∀ y ∈ lin A, ∃ b ∈ B, ∃ a ∈ A, u + y = b + a := by
    intro y hy
    rcases gap y hy with hyv|hyv
    · exact ⟨u,hu,y,hyv,rfl⟩
    subst y
    have hkeep : h+(u+v) ∈ A := by
      rcases gap _ ((lin A).add_mem hh hd) with ht|ht
      · exact ht
      exact (hne (binary_eq_zero (add_left_cancel (ht.trans (add_zero h).symm)))).elim
    refine ⟨v,hv,_,hkeep,?_⟩
    calc
      u + h = h + u := add_comm _ _
      _ = h + (u + v + v) := by rw [xcancel']
      _ = v + (h + (u+v)) := by ac_rfl
  have fill : ∀ y ∈ lin A, u+y ∈ B := by
    intro y hy
    apply mb
    intro a ha
    rw [add_assoc]
    exact cover _ ((lin A).add_mem hy (Submodule.subset_span ha))
  have he : (insert h A).image (fun y => u+y) = B := by
    apply eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
      apply fill
      rcases mem_insert.mp hy with rfl|hy
      · exact hh
      exact Submodule.subset_span hy
    · rw [card_image_of_injective _ (fun _ _ e => add_left_cancel e),
          card_insert_of_notMem hm,h3]
      exact hc
  apply hm
  apply ma
  intro w hw
  rw [← he] at hw
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  have hy' : y ∈ lin A := by
    rcases mem_insert.mp hy with rfl|hy
    · exact hh
    exact Submodule.subset_span hy
  refine ⟨0,h0,_,fill _ ((lin A).add_mem hh hy'),?_⟩
  rw [zero_add,add_left_comm]

/-- Lemma 9, local form. One shared nonzero span vector and both
    maximality conditions suffice, even without a prior size bound on B. -/
theorem lemma9_pair (ha : 0 ∈ A) (hb : 0 ∈ B) (h3 : A.card = 3)
    (ma : MaxLeft A B) (mb : MaxLeft B A)
    (meet : ∃ x : V, x ≠ 0 ∧ x ∈ lin A ∧ x ∈ lin B) : 5 ≤ B.card := by
  classical
  by_contra hbad
  have hc : B.card ≤ 4 := by omega
  have inj : ∀ u ∈ B, ∀ v ∈ B, u+v ∈ lin A → u = v :=
    fun _ hu _ hv hvu => no_collision ha h3 hc ma mb hu hv hvu
  obtain ⟨x,hx,hxa,hxb⟩ := meet
  obtain ⟨T,ht,hs⟩ := subset_sum_erase hxb
  have cle := card_le_card ht
  rw [card_erase_of_mem hb] at cle
  have small : T.card ≤ 3 := by omega
  have into : ∀ u ∈ T, u ∈ B := fun _ h => (mem_erase.mp (ht h)).2
  have nz : ∀ u ∈ T, u ≠ (0:V) := fun _ h => (mem_erase.mp (ht h)).1
  have size : T.card = 3 := by
    by_cases h : T.card = 0
    · rw [card_eq_zero.mp h,sum_empty] at hs
      exact (hx hs.symm).elim
    by_cases h1 : T.card = 1
    · obtain ⟨u,hu⟩ := card_eq_one.mp h1
      have ut : u ∈ T := by simp [hu]
      rw [hu,sum_singleton] at hs
      exact (nz u ut (inj u (into u ut) 0 hb (by rw [add_zero,hs]; exact hxa))).elim
    by_cases h2 : T.card = 2
    · obtain ⟨u,v,huv,htv⟩ := card_eq_two.mp h2
      rw [htv,sum_pair huv] at hs
      have hm : u+v ∈ lin A := hs.symm ▸ hxa
      exact (huv (inj u (into u (by simp [htv])) v (into v (by simp [htv])) hm)).elim
    omega
  have he : insert 0 T = B := by
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hb,fun _ h => into _ h⟩)
    rw [card_insert_of_notMem (fun h => nz 0 h rfl), size]
    exact hc
  obtain ⟨u,v,w,huv,huw,hvw,hT⟩ := card_eq_three.mp size
  have ut : u ∈ T := by simp [hT]
  have vt : v ∈ T := by simp [hT]
  have wt : w ∈ T := by simp [hT]
  rw [hT,sum_insert (by simp [huv,huw]),sum_pair hvw] at hs
  obtain ⟨h,hh,hm,gap⟩ := plane_gap ha h3
  have pick : ∃ a ∈ A, a+x ∈ A := by
    rcases gap x hxa with hmem|hmem
    · exact ⟨0,ha,by simpa using hmem⟩
    rw [hmem]
    obtain ⟨a,ha',hna⟩ := exists_mem_ne (show 1 < A.card by omega) (0:V)
    rcases gap _ ((lin A).add_mem (Submodule.subset_span ha') hh) with ha2|ht'
    · exact ⟨a,ha',ha2⟩
    exact (hna (add_right_cancel (ht'.trans (zero_add h).symm))).elim
  obtain ⟨a,ha',ha2⟩ := pick
  have new : a+u ∈ A := by
    apply ma
    intro b hb'
    rw [← he,hT] at hb'
    simp only [mem_insert,mem_singleton] at hb'
    rcases hb' with hh|hh|hh|hh <;> subst b
    · exact ⟨a,ha',u,into u ut,by rw [add_zero]⟩
    · exact ⟨a,ha',0,hb,by rw [xcancel',add_zero]⟩
    · refine ⟨_,ha2,w,into w wt,?_⟩
      rw [← hs, add_assoc a (u + (v+w)), add_assoc u (v+w), xcancel',add_assoc]
    · refine ⟨_,ha2,v,into v vt,?_⟩
      rw [← hs, add_assoc a (u + (v+w)), add_assoc u (v+w), add_comm v w,
        xcancel',add_assoc]
  have umem := (lin A).add_mem (Submodule.subset_span ha') (Submodule.subset_span new)
  rw [xcancel] at umem
  exact nz u ut (inj u (into u ut) 0 hb (by simpa using umem))

end Primrose
