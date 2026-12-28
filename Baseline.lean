module

public import Board
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# A physical placement with one replacement and all three pair shadows

The sum of a finite binary vector space of dimension at least two vanishes:
each shear permutes all vectors and fixes their sum. The resulting coordinate
equations annihilate every entry of that sum.
-/

namespace Primrose

open Finset Module

namespace Placement

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

theorem sum_vectors (hd : 2 ≤ finrank (ZMod 2) V) : (∑ v : V, v) = 0 := by
  classical
  let B := finBasis (ZMod 2) V
  let W := ∑ v : V, v
  have hcol : ∀ i, B.coord i W = 0 := by
    intro i
    obtain ⟨j, _, hji⟩ := exists_mem_ne
      (show 1 < (univ : Finset (Fin (finrank (ZMod 2) V))).card by
        rw [card_univ, Fintype.card_fin]
        exact hd) i
    have hz : B.coord i (B j) = 0 := by simp [Basis.coord_apply, hji]
    let f : V → V := fun x => x + B.coord i x • B j
    have hinv : Function.Involutive f := by
      intro x
      unfold f
      rw [map_add, map_smul, hz, smul_zero, add_zero, add_assoc,
        ZModModule.add_self, add_zero]
    let e : V ≃ V := ⟨f, f, hinv, hinv⟩
    have hsum : W + B.coord i W • B j = W := by
      have he := e.sum_comp (fun x => x)
      change ∑ x : V, (x + B.coord i x • B j) = W at he
      rwa [sum_add_distrib, ← Finset.sum_smul, ← map_sum] at he
    have hsmul : B.coord i W • B j = 0 :=
      add_left_cancel (hsum.trans (add_zero W).symm)
    exact (smul_eq_zero.mp hsmul).resolve_right (B.ne_zero j)
  change W = 0
  calc
    W = ∑ i, B.repr W i • B i := (B.sum_repr W).symm
    _ = 0 := by
      apply sum_eq_zero
      intro i _
      change B.coord i W • B i = 0
      rw [hcol, zero_smul]

end Placement

variable {I V : Type} [DecidableEq I] [Fintype I] [AddCommGroup V]
    [DecidableEq V] [Fintype V] [Module (ZMod 2) V]
    {S : I → Finset V} {L : V}

/-- Place a specified nonzero allowance at baseline -u, and change the
baseline-zero row to -L. The missing displacement zero is supplied by u. -/
theorem baseline (hcard : Fintype.card I = Fintype.card V)
    (hd : 2 ≤ Module.finrank (ZMod 2) V)
    (hz : ∀ i, (0 : V) ∈ S i)
    (hu : ∃ i, ∃ u ∈ S i, u ≠ (0 : V) ∧ u ≠ L) :
    ∃ (a : I → V) (e : I ≃ V) (b : I),
      (∀ i, i ≠ b → a i = e i) ∧ Ten.target a = L ∧ completePairs a S := by
  obtain ⟨i,u,hi,hu0,_huL⟩ := hu
  let e₀ : I ≃ V := Fintype.equivOfCardEq hcard
  let e := e₀.trans (Equiv.swap (e₀ i) (-u))
  have hei : e i = -u := by simp [e]
  let b : I := e.symm 0
  have heb : e b = 0 := e.apply_symm_apply 0
  have hib : i ≠ b := by
    intro h
    have z : -u = 0 := hei.symm.trans ((congrArg e h).trans heb)
    exact hu0 (neg_eq_zero.mp z)
  let a := Function.update (e : I → V) b (-L)
  have ha : ∀ j, j ≠ b → a j = e j := fun _ hj => Function.update_of_ne hj _ _
  refine ⟨a,e,b,ha,?_,?_,?_,?_⟩
  · have he : (∑ j, e j) = 0 :=
      (e.sum_comp (fun x => x)).trans (Placement.sum_vectors hd)
    have h₁ : (∑ j ∈ univ.erase b, e j) = 0 := by
      have h := sum_erase_add univ (fun j => e j) (mem_univ b)
      rw [heb, add_zero,he] at h
      exact h
    have h₂ : (∑ j ∈ univ.erase b, a j) = 0 := by
      rw [sum_congr (f := a) (g := fun j => e j) rfl
        (fun j hj => ha j (mem_erase.mp hj).1), h₁]
    unfold Ten.target
    rw [← sum_erase_add _ a (mem_univ b), h₂, zero_add]
    simp [a]
  · intro j y
    refine ⟨a j + y, ?_⟩
    simpa [member, Ten.offset] using hz j
  · intro j z
    refine ⟨z - a j, ?_⟩
    simpa [member, Ten.offset] using hz j
  · intro y z
    by_cases hyz : z - y = 0
    · refine ⟨i, ?_⟩
      simpa [member, Ten.offset, hyz, ha i hib, hei] using hi
    · let j := e.symm (z-y)
      have he : e j = z - y := e.apply_symm_apply _
      have hjb : j ≠ b := fun w => hyz (he.symm.trans ((congrArg e w).trans heb))
      refine ⟨j, ?_⟩
      simpa [member, Ten.offset, ha j hjb, he] using hz j

end Primrose
