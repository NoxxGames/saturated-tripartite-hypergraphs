module

public import PruneFibre
public import PruneGame
public import PruneCokernels

@[expose] public section

namespace Primrose
open Finset Pruning

/-- All simultaneous claims for the same explicitly pinned support, including
    the failure of strict positivity before pruning. -/
theorem proposition15 {r : ℕ} (hr : 0<r) :
    let g := chosen r
    Fintype.card (Label r) = 4*r+2 ∧
    Ten.physicalSaturated (base g) (allow g) ∧ completePairs (base g) (allow g) ∧
    (pins r).card = r ∧ Ten.legal (base g) (allow g) (pins r) takeY takeZ ∧
    (∀ x ∈ pins r, Ten.offset (base g) x (takeY x) (takeZ x) = 0) ∧
    Ten.signed (base g) (allow g) (pins r) takeY takeZ ∧
    fractional false (base g) (allow g) (rows r) (cols r) (syms r) ∧
    ¬fractional true (base g) (allow g) (rows r) (cols r) (syms r) ∧
    (∀ d : Triple r, Necessary ℝ g d ↔ raw g d ∧ evenPair d) ∧
    (zeros ℝ g).card = 1 + r + r*r/2 ∧ (zeros ℚ g).card = 1 + r + r*r/2 ∧
    (∀ d : Triple r, kept g (rx d.1) (cy d.2.1) (sz d.2.2) ↔ ∃ e, edge g e = d) ∧
    Function.Injective (edge g) ∧ Fintype.card (Edge r) = (r+1)*(6*r+5) ∧
    (∃ w : Edge r → ℚ, UnitMargins (edge g) w ∧ ∀ e, 0 < w e) ∧
    Host.signed (kept g) (pins r) takeY takeZ ∧ ¬ Pruning.Perfect g ∧
    (Host.test (kept g) 0 (pins r) takeY takeZ ∧ ¬Host.test (kept g) 1 (pins r) takeY takeZ) ∧
    affDim (polytope g) = 6*r*r + 2*r + 2 := by
  let g := chosen r
  have hg : Valid g := valid_chosen hr
  obtain ⟨s,c⟩ := saturated_start hr hg
  obtain ⟨szs,fs⟩ := residual_feasible hr hg
  obtain ⟨w,hw,hp⟩ := real_strict hr hg
  refine ⟨?_,s,c,card_pins r,pin_legal hr hg,pin_neutral g,szs,fs,residual_not_strict hr g,
    necessarily_zero hr hw hp,real_zero_count hr hg,zero_count_rat hr hg,retained_iff hr g,
    edge_inj hr g,card_edge hr,strict_solution hr hg,signed_table hr hg,no_perfect hr hg,
    depth_one hr hg,affine_dimension hr hg⟩
  simp only [Label,T,Fintype.card_prod,ZMod.card]
  omega

theorem proposition16 {r : ℕ} (hr : 0<r) :
    let g := chosen r
    (∀ b : PairB r → ℤ, Pruning.Extends g b ↔ ∑ e, b e = 1 ∧
      ((subtotal b : ℤ) : T r) = -g) ∧
    IsLeast {n | ∃ w : Edge r → ℤ, UnitMargins (edge g) w ∧ rowLoss w=n} (max 1 ((r/2:ℕ):ℤ)) ∧
    (∃ w : Edge r → ℤ, UnitMargins (edge g) w ∧ rowLoss w=minimum r ∧
        ∀ e : PairB r, |w (.inr e)| ≤ 1) ∧
    affDim (projection g) = 4*r+1 ∧
    (∀ b : PairB r → ℝ, Inside g b → affDim (fibre g b) = 6*r*r - 2*r + 1) := by
  have hg := valid_chosen hr
  exact ⟨signed_extension hr _, negative_minimum hr hg,mass_attained hr hg,
    projection_dimension hr hg,fun _ h => fibre_dimension hr hg h⟩

end Primrose
