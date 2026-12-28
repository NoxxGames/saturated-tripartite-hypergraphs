module
public import PrimrosePaper
@[expose] public section

/-!
# Revision 11. Statements at the parameters printed in the paper.

All 197 modules of the earlier proof project are included byte for byte.
This file isolates the revised assertions and some consequences a reader
can test directly. All counts refer to named physical edges.
-/
namespace Primrose.Revision11
open Finset Ten Sharp.Quant

/-- The sharper uniform construction on the same domain of sides and depths. -/
theorem sparse (m k : ℕ) [NeZero m] (hm : 11 ≤ m) (hk : 2 ≤ k) (range : k ≤ (m-3)/4) :
    ∃ (a : ZMod m → ZMod m) (S : ZMod m → Finset (ZMod m)),
      Resistant a S k ∧ m^2 ≤ (edges a S).card ∧
      (edges a S).card ≤ m^2 + 14*m*(Nat.sqrt m + k) ∧
      ((edges a S).card : ℝ) ≤ (m:ℝ)^2 + 14*((m:ℝ)^(3/2:ℝ)+m*k) := by
  obtain ⟨a,S,h,bd⟩ := theorem1 m k hm hk range
  have lo := shadow_floor _ (Host.ordinary_complete h.2.1)
  rw [ZMod.card,Host.ordinary_edges] at lo
  refine ⟨a,S,h,lo,bd,?_⟩
  have root : (m.sqrt:ℝ) ≤ Real.sqrt m := by
    have h₂ := Real.sqrt_le_sqrt (show (m.sqrt:ℝ)^2 ≤ m by
      rw [pow_two]
      exact_mod_cast Nat.sqrt_le m)
    rwa [Real.sqrt_sq (by positivity)] at h₂
  have exp : (m:ℝ)^(3/2:ℝ) = m * Real.sqrt m := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num,Real.rpow_add (by positivity),
      Real.rpow_one,Real.sqrt_eq_rpow]
  have up : ((edges a S).card:ℝ) ≤ (m:ℝ)^2 + 14*m*(m.sqrt+k:ℝ) := by exact_mod_cast bd
  rw [exp]
  nlinarith [mul_le_mul_of_nonneg_left root (show (0:ℝ) ≤ m by positivity)]

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] [AddCommGroup V]
  {a : I → V} {S : I → Finset V} {T : Finset I} {y z : I → V}
  {R : I → V → V → Prop} {u : ℕ}

/-- At equality in the fractional condition, retain the additional
strict size test before applying the signed equivalence. -/
theorem boundary (h0 : ∀ i, 0 ∈ S i) (e : I ≃ V) (b : I)
    (ha : ∀ i, i ≠ b → a i = e i) (hl : legal a S T y z) (hu : Damage.budget R u)
    (hm : Fintype.card V = 4*T.card + 3*u + 3) :
    realRank a T y z R ∧ Damage.positive a (fun _ => {0}) T y z R ∧
    Damage.positive a S T y z R ∧
    (u ≤ 2 → (Damage.signed a S T y z R ↔
     target a - (∑ i ∈ T, offset a i (y i) (z i)) ∈ generated S (univ \ T))) := by
  obtain ⟨x,g,f,s⟩ := lemma5 h0 e b ha hl hu hm.ge
  exact ⟨x,g,f,fun h => s (by omega)⟩

/-- The printed strict and non-strict estimates hold on one pair of tables.
The nonneutral weight is written as a fraction only at positive degree. -/
theorem quantitative (h0 : ∀ i, 0 ∈ S i) (e : I ≃ V) (b : I)
    (ha : ∀ i, i ≠ b → a i = e i) (hl : legal a S T y z) (hu : Damage.budget R u)
    (hd : 8*(T.card+u+1) < Fintype.card V - T.card) :
    let n := Fintype.card V - T.card
    let η := T.card + u + 1
    let X := univ \ T
    let Y := univ \ T.image y
    let Z := univ \ T.image z
    let ℓ := maxDegree X Y Z (extra a S R)
    let L := ((n:ℚ)-8*η)/(n*((n:ℚ)-5*η))
    let D := ((n:ℚ)-3*η-1)/(n*((n:ℚ)-η))
    ∃ w₀ w, Certificate a S R X Y Z n η w₀ w ∧
      0 < L ∧ L < D ∧
      (∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, Slack.live a R i j k →
        D ≤ w₀ i j k ∧ |w i j k - w₀ i j k| ≤ 3*L/10 ∧
        D - 3*L/10 ≤ w i j k ∧ 7*L/10 < w i j k) ∧
      (ℓ = 0 → w = w₀) ∧
      (0 < ℓ → ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, extra a S R i j k →
        w i j k = ((n:ℚ)-8*η)/(10*n*ℓ)) := by
  intro n η X Y Z ℓ L D
  have hd' : 8*η < n := hd
  obtain ⟨w₀,w,c⟩ := Sharp.lemma5_stronger_density h0 e b ha hl hu hd
  have l : L = lambdaSharp n η := by
    rw [lambda_formula hd']
    unfold L gap
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have d : D = direct n η := by
    unfold D direct
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [l,d]
  refine ⟨w₀,w,c,c.positive,c.comparison,?_,c.pair.unchanged,?_⟩
  · intro i hi j hj k hk he
    obtain ⟨lo,h⟩ := c.pair.neutral i hi j hj k hk he
    refine ⟨lo,h,?_,(c.pair.improved (by omega) hd' hi hj hk he).2⟩
    linarith only [lo,(abs_le.mp h).1]
  · intro _ i hi j hj k hk he
    exact (c.pair.extra i hi j hj k hk he).trans (epsilon_formula hd')

/-- No relation among the hole sets is required. -/
theorem independent_holes (e : I ≃ V) (b : I) (ha : ∀ i,i≠b → a i=e i)
    (side : Fintype.card V=32) {C D : Finset V}
    (ht : T.card=3) (hc : C.card=3) (hd : D.card=3) :
    let X := univ \ T
    let Y := univ \ C
    let Z := univ \ D
    ∃ w : I → V → V → ℚ,
    (∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z,
        (k = a i + j → 16 / 725 ≤ w i j k) ∧ (k ≠ a i + j → w i j k = 0)) ∧
    (∀ i ∈ X, (∑ j ∈ Y, ∑ k ∈ Z, w i j k) = 1) ∧
    (∀ j ∈ Y, (∑ i ∈ X, ∑ k ∈ Z, w i j k) = 1) ∧
    (∀ k ∈ Z, (∑ i ∈ X, ∑ j ∈ Y, w i j k) = 1) := by
  obtain ⟨w,hw,h⟩ := Sharp.side32 e b ha side ht hc hd
  exact ⟨w,fun i hi j hj k hk =>
    ⟨fun g => ((hw i hi j hj k hk).1 g).2,(hw i hi j hj k hk).2⟩,h⟩

theorem sharp_constants : Joint 3 ∧ ¬ Joint 2 ∧ Pure 2 ∧ ¬ Pure 1 := by
  refine ⟨lemma5_least.1,fun h => ?_,proposition12_least.1,fun h => ?_⟩
  · exact (show ¬(3:ℤ)≤2 by decide) (lemma5_least.2 (show (2:ℤ) ∈ {c | Joint c} from h))
  exact (show ¬(2:ℤ)≤1 by decide) (proposition12_least.2 (show (1:ℤ) ∈ {c | Pure c} from h))

end Primrose.Revision11
#print axioms Primrose.Revision11.sparse
#print axioms Primrose.Revision11.boundary
#print axioms Primrose.Revision11.quantitative
#print axioms Primrose.Revision11.independent_holes
#print axioms Primrose.Revision11.sharp_constants
