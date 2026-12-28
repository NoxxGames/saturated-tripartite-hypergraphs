module

public import PruneAdjustment
public import PrunePhysical
public import PruneCokernels
public import PruneSmall
public import PruneExample2
public import PruneExample3
public import PruneExample4

@[expose] public section

/-!
Appendix C of v10, saturated-boundary.tex and pruned-face.tex.

The named residual vertices are related to the original chart by survivedX,
survivedY and survivedZ. The edge index type has no multiplicities (edge_inj).
Theorem retained_iff proves exact coverage in the original physical labels.
All game assertions use the shared Host.test with the specified physical pins.
-/
namespace Primrose.Pruning
open Finset Ten

variable {r : ℕ} {g : T r}

lemma stabilizer_small (hr : 0 < r) (a : Label r)
    (h : ∀ z ∈ small r, a+z ∈ small r) : a = 0 := by
  have h₀ := h 0 (small_mem.mpr (.inl rfl))
  rw [add_zero,small_mem] at h₀
  rcases h₀ with h₀|rfl
  · exact h₀
  have h₁ := h (u r) (small_mem.mpr (.inr rfl))
  rw [small_mem] at h₁
  exact h₁.elim (fun e => False.elim (u_neg hr (eq_neg_of_add_eq_zero_left e)))
    (fun e => add_left_cancel (e.trans (add_zero _).symm))

lemma unique_missing (hr : 0 < r) (g : T r) (v : Label r) :
    (∃ a ∈ allow g (u r), ∃ b ∈ allow g (-u r), a+b = v) ↔ v ≠ L g := by
  rw [at_B hr,show allow g (u r) = Cyclic.finalRow (L g) (small r) by simp [allow]]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩ he
    rw [Cyclic.final_mem,← he,add_sub_cancel_left] at ha
    exact ha hb
  · intro h
    by_contra hn
    apply h
    symm
    apply sub_eq_zero.mp
    apply stabilizer_small hr
    intro b hb
    by_contra hm
    have ha : v-b ∈ Cyclic.finalRow (L g) (small r) := by
      rw [Cyclic.final_mem,show L g - (v-b) = L g - v + b by abel]
      exact hm
    exact hn ⟨v-b,ha,b,hb,sub_add_cancel ..⟩

lemma reflected (hr : 0 < r) (g : T r) (v : Label r) :
    v ∈ allow g (-u r) ↔ L g - v ∉ allow g (u r) := by
  rw [at_B hr,show allow g (u r) = Cyclic.finalRow (L g) (small r) by simp [allow],
    Cyclic.final_mem,sub_sub_cancel,not_not]

/-- The initial saturated NO instance and the specified neutral history. -/
theorem saturated_boundary (hr : 0 < r) (hg : Valid g) :
    Fintype.card (Label r) = 4*r+2 ∧
    physicalSaturated (base g) (allow g) ∧ completePairs (base g) (allow g) ∧
    (pins r).card = r ∧ legal (base g) (allow g) (pins r) takeY takeZ ∧
    (∀ x ∈ pins r, offset (base g) x (takeY x) (takeZ x) = 0) ∧
    signed (base g) (allow g) (pins r) takeY takeZ ∧
    fractional false (base g) (allow g) (rows r) (cols r) (syms r) ∧
    ¬ fractional true (base g) (allow g) (rows r) (cols r) (syms r) := by
  obtain ⟨hs,hp⟩ := saturated_start hr hg
  obtain ⟨hz,hq⟩ := residual_feasible hr hg
  refine ⟨?_,hs,hp,card_pins _,pin_legal hr hg,pin_neutral _,hz,hq,residual_not_strict hr _⟩
  simp only [Label,Fintype.card_prod,ZMod.card]
  omega

/-- Proposition 15. Necessary zeros are defined over real nonnegative
solutions. Strict feasibility on the complement is certified over ℚ. -/
theorem proposition15 (hr : 0 < r) (hg : Valid g) :
    Fintype.card (Row r) = 3*r+2 ∧ Fintype.card (Side r) = 3*r+2 ∧
    (∀ d : Triple r, Necessary ℝ g d ↔ raw g d ∧ evenPair d) ∧
    (zeros ℝ g).card = 1+r+r*r/2 ∧
    (∀ d : Triple r, kept g (rx d.1) (cy d.2.1) (sz d.2.2) ↔ ∃ e, edge g e = d) ∧
    Function.Injective (edge g) ∧
    Host.fractional true (kept g) (rows r) (cols r) (syms r) ∧
    Host.signed (kept g) (pins r) takeY takeZ ∧ ¬ Perfect g ∧
    (Host.test (kept g) 0 (pins r) takeY takeZ ∧ ¬ Host.test (kept g) 1 (pins r) takeY takeZ) ∧
    Fintype.card (Edge r) = (r+1)*(6*r+5) ∧ affDim (polytope g) = 6*r*r + 2*r + 2 := by
  obtain ⟨_,hw,hp⟩ := real_strict hr hg
  exact ⟨card_row hr,card_side _,necessarily_zero hr hw hp,zero_count hr hw hp,retained_iff hr g,
    edge_inj hr g,strict_table hr hg,signed_table hr hg,no_perfect hr hg,depth_one hr hg,
    card_edge hr,affine_dimension hr hg⟩

/-- Proposition 16 stated directly on the original labels. See also
signed_extension and negative_minimum for the indexed edge vector form. -/
theorem proposition16 (hr : 0 < r) (hg : Valid g) :
    (∀ b : PairB r → ℤ, (∃ w, SignedArray g w ∧ onB w = b) ↔
      (∑ e, b e) = 1 ∧ ((subtotal b : ℤ) : T r) = -g) ∧
    IsLeast {n : ℤ | ∃ w, SignedArray g w ∧ negative (onB w) = n}
      (max 1 ((r/2:ℕ):ℤ)) ∧
    ∃ w, SignedArray g w ∧ negative (onB w) = minimum r ∧ ∀ i, |onB w i| ≤ 1 :=
  ⟨physical_extension hr g,physical_minimum hr hg⟩

theorem row_projection (hr : 0 < r) (hg : Valid g) :
    (residue r).ker.index = 2*r+1 ∧
    (∀ b, Extends g b ↔ totalB r ℝ b = 1) ∧
    (∀ b, b ∈ affineSpan ℝ (projection g) ↔ totalB r ℝ b = 1) ∧
    affDim (projection g) = 4*r+1 ∧
    ∀ b, Inside g b → affDim (fibre g b) = 6*r*r - 2*r + 1 := by
  obtain ⟨w,hw,_⟩ := mass_attained hr hg
  have h := (project_iff g (projectB r ℤ w)).mp ⟨w,hw,rfl⟩
  exact ⟨(projection_index hr h).2,real_extension hr g,projection_hull hr hg,
    projection_dimension hr hg,fun _ => fibre_dimension hr hg⟩

theorem small_projections :
    projection (chosen 1) ≠ simplex 1 ∧ projection (chosen 2) = simplex 2 ∧
    projection (chosen 3) = simplex 3 ∧ projection (chosen 4) = simplex 4 := by
  rw [← valid_unique (show Valid (1:T 1) from .inl ⟨rfl,rfl⟩),
    ← valid_unique Example2.example_valid,← valid_unique Example3.example_valid,
    ← valid_unique Example4.example_valid]
  exact ⟨proper_projection,Example2.whole,Example3.whole,Example4.whole⟩






end Primrose.Pruning
