module

public import PruneRank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.Basis

@[expose] public section

namespace Primrose.Pruning
open Finset

variable {r : ℕ} {g : T r}

lemma rational_real {w : Edge r → ℚ} (hw : UnitMargins (edge g) w) :
    UnitMargins (edge g) (fun e => (w e : ℝ)) := by
  have hc (d : Triple r) (v : Node r) : ((column ℚ d v : ℚ) : ℝ) = column ℝ d v := by
    simp [column,atom,Pi.single_apply,apply_ite Rat.cast]
  funext v
  have h := congrArg (fun t : ℚ => (t:ℝ)) (congrFun hw v)
  simp only [inc_apply,Pi.one_apply,Rat.cast_sum,Rat.cast_mul,Rat.cast_one,hc] at h
  exact (inc_apply _ _ v).trans h

theorem real_strict (hr : 0 < r) (hg : Valid g) :
    ∃ w : Edge r → ℝ, UnitMargins (edge g) w ∧ ∀ e, 0 < w e := by
  obtain ⟨w,h,p⟩ := strict_solution hr hg
  exact ⟨_,rational_real h,fun e => by exact_mod_cast p e⟩

theorem real_zero_count (hr : 0 < r) (hg : Valid g) :
    (zeros ℝ g).card = 1 + r + r*r/2 := by
  obtain ⟨_,hw,hp⟩ := real_strict hr hg
  exact zero_count hr hw hp

def polytope (g : T r) : Set (Edge r → ℝ) :=
  {w | UnitMargins (edge g) w ∧ ∀ e, 0 ≤ w e}

noncomputable def affDim {D : Type} [AddCommGroup D] [Module ℝ D] (s : Set D) :=
  Module.finrank ℝ (vectorSpan ℝ s)

section Slice
variable {E : Type} [Fintype E] [Nonempty E] {D : Type} [AddCommGroup D] [Module ℝ D]

lemma small_step (x y : E → ℝ) (h : ∀ e, 0 < x e) :
    ∃ t : ℝ, 0 < t ∧ ∀ e, 0 ≤ (x + t • y) e := by
  obtain ⟨a,ha⟩ := Finite.exists_max (fun i => -y i / x i)
  let M := max 1 (-y a / x a)
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M⁻¹,inv_pos.mpr hm,?_⟩
  intro i
  have hi : -y i / x i ≤ M := (ha i).trans (le_max_right ..)
  have hj := (div_le_iff₀ (h i)).mp hi
  change 0 ≤ x i + M⁻¹ * y i
  apply nonneg_of_mul_nonneg_right _ hm
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ hm.ne',one_mul]
  linarith

def slice (D₀ : (E → ℝ) →ₗ[ℝ] D) (b : D) : Set (E → ℝ) :=
  {w | D₀ w = b ∧ ∀ i, 0 ≤ w i}

lemma span_slice (D₀ : (E → ℝ) →ₗ[ℝ] D) (b : D)
    {x : E → ℝ} (hx : D₀ x = b) (hp : ∀ i, 0 < x i) :
    vectorSpan ℝ (slice D₀ b) = LinearMap.ker D₀ := by
  have hx' : x ∈ slice D₀ b := ⟨hx,fun i => (hp i).le⟩
  apply le_antisymm
  · rw [vectorSpan_eq_span_vsub_set_right ℝ hx',Submodule.span_le]
    rintro _ ⟨y,hy,rfl⟩
    change D₀ (y-x) = 0
    rw [map_sub,hy.1,hx,sub_self]
  · intro y hy
    obtain ⟨t,ht,h⟩ := small_step x y hp
    have hw : x + t • y ∈ slice D₀ b := by
      exact ⟨by rw [map_add,map_smul,hx,LinearMap.mem_ker.mp hy,smul_zero,add_zero],h⟩
    have ht' := vsub_mem_vectorSpan ℝ hw hx'
    change x + t • y - x ∈ _ at ht'
    rw [add_sub_cancel_left] at ht'
    have hk := (vectorSpan ℝ (slice D₀ b)).smul_mem t⁻¹ ht'
    rwa [inv_smul_smul₀ ht.ne'] at hk

end Slice

instance edge_nonempty : Nonempty (Edge r) := ⟨.inr (.inl 0)⟩

lemma span_polytope (hr : 0 < r) (hg : Valid g) :
    vectorSpan ℝ (polytope g) = LinearMap.ker (inc ℝ (edge g)) := by
  obtain ⟨w,h,p⟩ := real_strict hr hg
  exact span_slice _ _ h p

theorem affine_dimension (hr : 0 < r) (hg : Valid g) :
    affDim (polytope g) = 6*r*r + 2*r + 2 := by
  rw [affDim,span_polytope hr hg]
  exact (incidence_rank ℝ hr g).2



end Primrose.Pruning
