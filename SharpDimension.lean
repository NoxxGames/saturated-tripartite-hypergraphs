module

public import SharpRelations

@[expose] public section

/-! Compute the exact rank in the zero-extended Plane of RealSpan. In the
quotient there are 3r free deleted coordinates and four further coordinates
for the three live column labels and the common row-minus-column difference. -/
namespace Primrose.Sharp.Klein
open Finset Slack Balance Module
open OddCase (step)

abbrev Index (r : ℕ) := Nodes (ZMod r) (ZMod r) ⊕ Q
abbrev Values (r : ℕ) := Index r → ℝ

variable {r : ℕ} [NeZero r]

noncomputable def e (x : Index r) : Values r := Pi.single x 1

noncomputable def code : Nodes (V r) (V r) → Values r
  | .inl (a, i) =>
      if a = 0 then e (.inl (row i)) else e (.inr a) + e (.inr 0)
  | .inr (.inl (b, j)) =>
      if b = 0 then e (.inl (col j)) else e (.inr b)
  | .inr (.inr (c, k)) =>
      if c = 0 then e (.inl (symb k))
      else -(e (.inr (step c)) + e (.inr (other c)) + e (.inr 0))

noncomputable def gen : Index r → W r
  | .inl (.inl i) => P 0 i
  | .inl (.inr (.inl j)) => B 0 j
  | .inl (.inr (.inr k)) => C 0 k
  | .inr a => if a = 0 then delta r else B a 0

theorem code_zero (r : ℕ) [NeZero r] : columns r ≤ LinearMap.ker (extend code) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,i⟩, hi, ⟨b,j⟩, hj, ⟨c,k⟩, hk, he, rfl⟩
  have ha : a ≠ 0 := (mem_X _).mp hi
  have hb : b ≠ 0 := (mem_X _).mp hj
  have hc : c ≠ 0 := (mem_X _).mp hk
  have eq : c = a + b := congrArg Prod.fst he.1
  change extend code (edgeVector (a,i) (b,j) (c,k)) = 0
  simp only [edgeVector, unitV, map_add, extend_single, row, col, symb, code,
    ite_eq_right ha, ite_eq_right hb, ite_eq_right hc]
  rcases partners a b c ha hb hc eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> abel

noncomputable def project (r : ℕ) [NeZero r] : W r →ₗ[ℝ] Values r :=
  (columns r).liftQ (extend code) (code_zero r)

theorem project_row (a : Q) (i : ZMod r) : project r (P a i) = code (row (a,i)) := by
  rw [P, project, Submodule.mkQ_apply, Submodule.liftQ_apply, unitV, extend_single]

theorem project_col (a : Q) (i : ZMod r) : project r (B a i) = code (col (a,i)) := by
  rw [B, project, Submodule.mkQ_apply, Submodule.liftQ_apply, unitV, extend_single]

theorem project_symb (a : Q) (i : ZMod r) : project r (C a i) = code (symb (a,i)) := by
  rw [C, project, Submodule.mkQ_apply, Submodule.liftQ_apply, unitV, extend_single]

theorem project_gen (x : Index r) : project r (gen x) = e x := by
  rcases x with (i | j | k) | a
  · rw [gen, project_row, row, code, ite_eq_left rfl]
    rfl
  · rw [gen, project_col, col, code, ite_eq_left rfl]
    rfl
  · rw [gen, project_symb, symb, code, ite_eq_left rfl]
    rfl
  · by_cases h : a = 0
    · subst a
      simp only [gen, ite_true, delta, map_sub, project_row, project_col, row, col, code,
        ite_eq_right anchor_ne]
      abel
    · simp only [gen, ite_eq_right h, project_col, col, code]

theorem expand_code (x : Nodes (V r) (V r)) :
    extend gen (code x) = (columns r).mkQ (unitV x) := by
  rcases x with ⟨a,i⟩ | ⟨b,j⟩ | ⟨c,k⟩
  · change _ = P a i
    by_cases h : a = 0
    · subst a
      simp only [code, ite_true, e, extend_single, row, gen]
    · simp only [code, ite_eq_right h, e, map_add, extend_single, gen, ite_true]
      exact (P_form h i).symm
  · change _ = B b j
    by_cases h : b = 0
    · subst b
      simp only [code, ite_true, e, extend_single, col, gen]
    · simp only [code, ite_eq_right h, e, extend_single, gen]
      exact (B_const h j).symm
  · change _ = C c k
    by_cases h : c = 0
    · subst c
      simp only [code, ite_true, e, extend_single, symb, gen]
    · obtain ⟨ha,hb,_⟩ := companions c h
      simp only [code, ite_eq_right h, e, map_neg, map_add, extend_single, gen,
        ite_eq_right ha, ite_eq_right hb, ite_true]
      exact (C_form h k).symm

/-- A two-sided coordinate system, including the coordinates of removed vertices. -/
noncomputable def quotientEquiv (r : ℕ) [NeZero r] : W r ≃ₗ[ℝ] Values r := by
  apply LinearEquiv.ofLinearMap (project r) (extend gen)
  · apply (Pi.basisFun ℝ (Index r)).ext
    intro x
    rw [Pi.basisFun_apply, LinearMap.comp_apply, extend_single, project_gen]
    rfl
  · have eq : (extend gen).comp (extend code) = (columns r).mkQ := by
      apply (Pi.basisFun ℝ (Nodes (V r) (V r))).ext
      intro x
      rw [Pi.basisFun_apply, LinearMap.comp_apply, extend_single]
      exact expand_code x
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := (columns r).mkQ_surjective w
    rw [LinearMap.comp_apply, LinearMap.id_apply, project, Submodule.mkQ_apply,
      Submodule.liftQ_apply]
    exact LinearMap.congr_fun eq v

theorem quotient_dimension (r : ℕ) [NeZero r] : finrank ℝ (W r) = 3*r + 4 := by
  rw [(quotientEquiv r).finrank_eq, finrank_pi]
  simp only [Index, Nodes, Fintype.card_sum, ZMod.card, show Fintype.card Q = 4 by decide]
  omega

theorem exact_rank (r : ℕ) [NeZero r] : finrank ℝ (columns r) = 9*r - 4 := by
  have total := (columns r).finrank_quotient_add_finrank
  change finrank ℝ (W r) + finrank ℝ (columns r) = finrank ℝ (Nodes (V r) (V r) → ℝ) at total
  rw [quotient_dimension, finrank_pi] at total
  simp only [Nodes, Fintype.card_sum, side] at total
  omega

theorem rank_deficit (r : ℕ) [NeZero r] :
    finrank ℝ (columns r) + 2 = 3 * (X r).card - 2 := by
  rw [exact_rank, X_size]
  have := NeZero.pos r
  omega

theorem Placement.exact_rank {S : V r → Finset (V r)} {y z : V r → V r}
    (hp : Placement r S y z) :
    finrank ℝ (Submodule.span ℝ {e | ∃ i ∈ univ \ pins r, ∃ j ∈ univ \ (pins r).image y,
      ∃ k ∈ univ \ (pins r).image z, live id Damage.empty i j k ∧ e = edgeVector i j k}) =
      9*r - 4 := by
  rw [hp.col, hp.symb, survivor]
  exact Klein.exact_rank r

end Primrose.Sharp.Klein
