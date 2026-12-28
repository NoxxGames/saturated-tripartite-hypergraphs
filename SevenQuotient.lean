module

public import SevenLabels

@[expose] public section

/-! The order-seven countercontrol has a free third coordinate in its
presentation. Both the bad degree and the actual witness are in SevenLabels. -/
namespace Primrose.SignedPart.Seven
open Finset Ten

theorem okay (i j : G) (e : bad i j = false) :
    survives base S cut i j (base i+j) := by
  refine ⟨by simp [member,offset,S],?_⟩
  simp [cut,e]

theorem all_eq : Laws (survives base S cut) F C D := by
  rintro i j k ⟨he,hf⟩
  have hk := sub_eq_iff_eq_add.mp (sub_eq_zero.mp (mem_singleton.mp he))
  exact signed_relation (show Slack.live base cut i j k from ⟨hk,hf⟩)

theorem coordinates {W : Type} [AddCommGroup W] (f g h : G → W)
    (law : Laws (survives base S cut) f g h) :
    ∃ p q v : W, (∀ i, f i = p + F i • v) ∧
      (∀ j, g j = q + C j • v) ∧ (∀ k, h k = p + q + D k • v) := by
  let v := f 5 - f 0
  have e (j : G) : f 0 + g j = h (4+j) :=
    law 0 j _ (okay _ _ ((by decide +kernel : ∀ x : G, bad 0 x = false) j))
  have gg (j : G) : g j = g 6 + C j • v := by
    have aux (n : ℕ) : ∀ j : G, (j+1).val ≤ n → g j = g 6 + C j • v := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro w hw
        by_cases h₁ : w=6
        · subst w
          rw [show C 6 = 0 by decide,zero_smul,add_zero]
        have claim : ∀ j : G, j ≠ 6 → bad 5 (j-1) = false ∧
            base 5 + (j-1) = 4+j ∧ (j-1+1).val < (j+1).val ∧ C j = C (j-1)+1 :=
          by decide +kernel
        obtain ⟨b,c,lt,hC⟩ := claim w h₁
        have eq := law _ _ _ (okay 5 (w-1) b)
        rw [c,← e,ih _ (lt_of_lt_of_le lt hw) (w-1) le_rfl] at eq
        apply add_left_cancel (a:=f 0)
        rw [← eq,hC,add_smul,one_zsmul]
        unfold v
        abel
    exact aux _ j le_rfl
  have hh (k : G) : h k = (f 0 - F 0 • v) + g 6 + D k • v := by
    have hk : ∀ j : G, 4+(j-4)=j ∧ C (j-4) = D j-F 0 := by decide +kernel
    have h' := e (k-4)
    rw [(hk _).1,gg,(hk _).2,sub_smul] at h'
    rw [← h'];abel
  refine ⟨f 0 - F 0 • v,g 6,v,?_,gg,hh⟩
  intro i
  obtain ⟨j,hj⟩ := (by decide +kernel : ∀ i : G, ∃ j, bad i j = false) i
  have l := okay i j hj
  have a := law _ _ _ l
  rw [gg,hh,← all_eq _ _ _ l,add_smul] at a
  exact add_right_cancel (b:=g 6+C j • v) (a.trans (by abel))

theorem exact_group :
    Nonempty (whole base S cut ≃+ ℤ × ℤ × ℤ) := by
  have heq : Live base S ∅ (fun _=>0) (fun _=>0) cut = survives base S cut := by
    funext i j k
    simp [survives,Live,member]
  unfold whole
  rw [heq]
  have ke : emptyRelations (survives base S cut) = (direct F C D).ker := by
    refine direct_exact all_eq ?_
    intro W inst f g h law
    obtain ⟨p,q,v,hf,hg,hh⟩ := coordinates f g h law
    exact ⟨zmultiplesHom _ v,p,q,hf,hg,hh⟩
  have onto : Function.Surjective (direct F C D) := by
    let K := (direct F C D).range
    have row : (1,0,(-1:ℤ)) ∈ K :=
      ⟨rowG 6,by rw [direct,evaluate_row,show F 6 = -1 by decide]⟩
    have col : (0,1,(0:ℤ)) ∈ K :=
      ⟨colG 6,by rw [direct,evaluate_col,show C 6 = 0 by decide]⟩
    have e : (0,1,(1:ℤ)) ∈ K :=
      ⟨colG 0,by rw [direct,evaluate_col,show C 0 = 1 by decide]⟩
    have last : (0,0,(1:ℤ)) ∈ K := by simpa using K.sub_mem e col
    have r : (1,0,(0:ℤ)) ∈ K := by simpa using K.add_mem row last
    rintro ⟨x,y,z⟩
    apply AddMonoidHom.mem_range.mp
    change (x,y,z) ∈ K
    simpa using K.add_mem (K.add_mem (K.zsmul_mem r x) (K.zsmul_mem col y)) (K.zsmul_mem last z)
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq ke).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ onto)⟩

theorem not_predicted : ¬Nonempty (whole base S cut ≃+ ℤ × ℤ × G) := by
  rintro ⟨e⟩
  obtain ⟨a⟩ := exact_group
  let b := e.symm.trans a
  let x : ℤ × ℤ × G := (0,0,1)
  have h : (7:ℕ) • x = 0 := by decide +kernel
  have he : (7:ℕ) • b x = 0 := by rw [← map_nsmul,h,map_zero]
  have hz : b x = 0 := by
    obtain ⟨u,v,w,hx⟩ : ∃ u v w, b x = (u,v,w) := ⟨_,_,_,rfl⟩
    rw [hx] at he ⊢
    simp [Prod.ext_iff] at he ⊢
    exact he
  exact (by decide +kernel : x ≠ 0) (b.injective (hz.trans (map_zero _).symm))

end Primrose.SignedPart.Seven
