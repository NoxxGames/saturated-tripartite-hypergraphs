module

public import SevenQuotient

@[expose] public section

namespace Primrose.SignedPart.Seven
open Finset Balance Slack Module

noncomputable def L : Submodule ℝ (Plane G G) :=
  Submodule.span ℝ {e | ∃ i j k, survives base S cut i j k ∧ e = edgeVector i j k}

abbrev P := Plane G G
abbrev U := ℝ × ℝ × ℝ
noncomputable def eval : Nodes G G → U
  | .inl i => (1,0,F i)
  | .inr (.inl j) => (0,1,C j)
  | .inr (.inr k) => (-1,-1,-(D k:ℝ))

theorem ker : L ≤ LinearMap.ker (Sharp.extend eval) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,k,he,rfl⟩
  change Sharp.extend eval (edgeVector i j k) = 0
  have rel : (F i : ℝ) + C j = D k := by exact_mod_cast all_eq i j k he
  simp [edgeVector,unitV,Sharp.extend_single,row,col,symb,eval,Prod.ext_iff,rel]

noncomputable def maps := L.liftQ (Sharp.extend eval) ker

theorem onto : Function.Surjective maps := by
  have p (v : Nodes G G) : maps (L.mkQ (unitV v)) = eval v := by
    rw [maps,Submodule.mkQ_apply,Submodule.liftQ_apply,unitV,Sharp.extend_single]
  rintro ⟨x,y,z⟩
  refine ⟨x • (L.mkQ (unitV (row 6))) + y • (L.mkQ (unitV (col 6))) +
    (z+x) • (L.mkQ (unitV (col 0)) - L.mkQ (unitV (col 6))),?_⟩
  simp only [map_add,map_sub,map_smul,p,row,col,eval,show C 6=0 by decide,
    show C 0=1 by decide,show F 6= -1 by decide,Prod.ext_iff]
  simp

noncomputable def readout (p q r : P ⧸ L) : U →ₗ[ℝ] P ⧸ L where
  toFun x := x.1 • p + x.2.1 • q + x.2.2 • r
  map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add,add_smul];abel
  map_smul' := by intro c x; simp [smul_add,smul_smul]

theorem inj : Function.Injective maps := by
  let r := fun i : G => L.mkQ (unitV (row i))
  let b := fun j : G => L.mkQ (unitV (col j))
  let v := fun k : G => - L.mkQ (unitV (symb k))
  have law : Laws (survives base S cut) r b v := by
    intro i j k he
    unfold r b v
    rw [← map_add,eq_neg_iff_add_eq_zero,← map_add,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨i,j,k,he,rfl⟩
  obtain ⟨p,q,t,hi,hj,hk⟩ := coordinates r b v law
  let out := readout p q t
  have eq : (out.comp maps).comp L.mkQ = L.mkQ := by
    apply (Pi.basisFun ℝ (Nodes G G)).ext
    intro a
    rw [Pi.basisFun_apply,LinearMap.comp_apply,LinearMap.comp_apply,maps,Submodule.mkQ_apply,
      Submodule.liftQ_apply,Sharp.extend_single,← Submodule.mkQ_apply]
    rcases a with i|j|k
    · change (readout p q t) (1,0,(F i:ℝ)) = r i
      simp [hi,readout,Int.cast_smul_eq_zsmul]
    · change (readout p q t) (0,1,(C j:ℝ)) = b j
      simp [hj,readout,Int.cast_smul_eq_zsmul]
    · change (readout p q t) (-1,-1,-(D k:ℝ)) = L.mkQ (unitV (symb k))
      have hh := hk k
      unfold v at hh
      rw [← neg_neg (L.mkQ (unitV (symb k))),hh]
      simp [readout,Int.cast_smul_eq_zsmul]
      abel
  have left : Function.LeftInverse out maps := by
    intro x
    obtain ⟨z,rfl⟩ := L.mkQ_surjective x
    exact DFunLike.congr_fun eq z
  exact left.injective

theorem rank : finrank ℝ L = 18 := by
  have a := LinearMap.finrank_le_finrank_of_injective inj
  have b := LinearMap.finrank_le_finrank_of_surjective onto
  have h := Submodule.finrank_quotient_add_finrank L
  have u : finrank ℝ U = 3 := by simp [U,finrank_prod]
  have d : finrank ℝ (Plane G G) = 21 := by simp [Plane,Nodes,G,ZMod.card]
  rw [u] at a b
  rw [d] at h
  omega

end Primrose.SignedPart.Seven
