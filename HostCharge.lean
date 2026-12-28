module

public import General
public import DamagedSigned

@[expose] public section

/-! Charge necessity on arbitrary physical labels (not even necessarily surjective). -/
namespace Primrose
open Finset Ten
namespace PadInt

variable {I G W : Type} [DecidableEq I] [Fintype I] [AddCommGroup G]
  {a c w : I → G} {S : I → Finset G} {y z : I → I} {T : Finset I}

def live (H : I → I → I → Prop) (T : Finset I) (y z : I → I) (i j k : I) : Prop :=
  i ∉ T ∧ j ∉ T.image y ∧ k ∉ T.image z ∧ H i j k

theorem via_quotient {H : I → I → I → Prop}
    (kill : ∀ {W : Type} [AddCommGroup W] (f g h : I → W),
      SignedPart.Laws (live H T y z) f g h →
      (∑ i ∈ univ \ T, f i) + (∑ j ∈ univ \ T.image y, g j) -
        (∑ k ∈ univ \ T.image z, h k) = 0) :
    Host.signed H T y z := by
  let E := live H T y z
  have q := kill _ _ _ (SignedPart.project_laws E)
  have h : demand T y z ∈ SignedPart.lattice E := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change SignedPart.project E (demand T y z) = 0
    rw [demand_columns,map_add,map_add,map_sum,map_sum,map_sum]
    simpa only [sum_neg_distrib,sub_neg_eq_add] using q
  obtain ⟨m,hm,eq⟩ := h
  exact ⟨m,hm,congrFun (congrArg Prod.fst eq),congrFun (congrArg (fun u => u.2.1) eq),
    congrFun (congrArg (fun u => u.2.2) eq)⟩

theorem charge (hl : Host.legal (Host.chart a c w S) T y z) :
    (∑ k ∈ univ \ T.image z, w k) - (∑ j ∈ univ \ T.image y, c j) -
      (∑ i ∈ univ \ T, a i) =
      Host.charge a c w - (∑ i ∈ T, (w (z i) - c (y i) - a i)) := by
  rw [sum_sdiff_eq_sub (subset_univ _),sum_sdiff_eq_sub (subset_univ _),
    sum_sdiff_eq_sub (subset_univ _),sum_image hl.1,sum_image hl.2.1]
  simp only [Host.charge,sum_sub_distrib]
  abel

theorem part_sum (D : Finset I) (u : I → G) :
    (∑ i, (if i ∈ D then (0 : ℤ) else 1) • u i) = ∑ i ∈ univ \ D, u i := by
  rw [sum_sdiff_eq_sub (subset_univ _)]
  calc
    _ = ∑ i, (u i - if i ∈ D then u i else 0) := by
      apply sum_congr rfl
      intro j _
      split <;> simp
    _ = _ := by rw [sum_sub_distrib,sum_ite_mem,univ_inter]

theorem weight_sum (v : I → I → I → ℤ) (a c w : I → G)
    (hr : ∀ i, (∑ j, ∑ k, v i j k) = if i ∈ T then 0 else 1)
    (hc : ∀ j, (∑ i, ∑ k, v i j k) = if j ∈ T.image y then 0 else 1)
    (hs : ∀ k, (∑ i, ∑ j, v i j k) = if k ∈ T.image z then 0 else 1) :
    (∑ i, ∑ j, ∑ k, v i j k • (w k - c j - a i)) =
    (∑ k ∈ univ \ T.image z, w k) - (∑ j ∈ univ \ T.image y, c j) -
      (∑ i ∈ univ \ T, a i) := by
  have sr : (∑ i, ∑ j, ∑ k, v i j k • a i) = ∑ i ∈ univ \ T, a i := by
    simp only [← sum_smul,hr]
    exact part_sum T a
  have sc : (∑ i, ∑ j, ∑ k, v i j k • c j) = ∑ j ∈ univ \ T.image y, c j := by
    rw [sum_comm]
    simp only [← sum_smul,hc]
    exact part_sum _ c
  have ss : (∑ i, ∑ j, ∑ k, v i j k • w k) = ∑ k ∈ univ \ T.image z, w k := by
    have sw (i : I) : (∑ j, ∑ k, v i j k • w k) = ∑ k, ∑ j, v i j k • w k := sum_comm
    simp_rw [sw]
    rw [sum_comm]
    simp only [← sum_smul,hs]
    exact part_sum _ w
  simp only [smul_sub,sum_sub_distrib,sr,sc,ss]

end PadInt

/-- One direction of the padded charge test, with no multiplicity or size
hypotheses whatsoever. -/
theorem padded_necessary {I G : Type} [DecidableEq I] [Fintype I] [AddCommGroup G]
    {a c w : I → G} {S : I → Finset G} {y z : I → I} {T : Finset I}
    (hleg : Host.legal (Host.chart a c w S) T y z)
    (hsig : Host.signed (Host.chart a c w S) T y z) :
    Host.charge a c w - (∑ i ∈ T, (w (z i) - c (y i) - a i)) ∈ generated S (univ \ T) := by
  obtain ⟨v,hv,hr,hc,hs⟩ := hsig
  rw [← PadInt.charge hleg,← PadInt.weight_sum v a c w hr hc hs]
  let A := generated S (univ \ T)
  refine A.sum_mem fun i _ => A.sum_mem fun j _ => A.sum_mem fun k _ => ?_
  by_cases he : v i j k = 0
  · rw [he,zero_zsmul];exact A.zero_mem
  obtain ⟨hi,_,_,hd⟩ := hv i j k he
  exact A.zsmul_mem (AddSubgroup.subset_closure (k := {u | ∃ l ∈ univ \ T, u ∈ S l})
    ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩,hd⟩) _

end Primrose
