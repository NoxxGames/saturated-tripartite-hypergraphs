module

public import Theorem2

@[expose] public section

/-! Direct cross-checks of the manuscript arithmetic. The minimum claims
    use the two spectra from Theorem2, not just evaluation of the formulae. -/

namespace Primrose
open Ten

theorem paper_minima (d : ℕ) (hd : 2 ≤ d) :
    IsLeast {N : ℕ | ∃ (a : Rows d → Binary d) (S : Rows d → Finset (Binary d)),
      physicalSaturated a S ∧ accepts a S (d-2) ∧ (edges a S).card = N}
      (if d = 2 then 24 else (2^d)*(2^d + 3*(d-1))) ∧
    IsLeast {N : ℕ | ∃ (a : Rows d → Binary d) (S : Rows d → Finset (Binary d)),
      physicalSaturated a S ∧ (∀ k ≤ d-2, allSigned a S k) ∧ (edges a S).card = N}
      ((2^d)*(2^d + d*(d-1))) :=
  ⟨(theorem2 d hd).strategicMin, (theorem2 d hd).universalMin⟩

theorem side_four :
    IsLeast (strategicSpectrum (Rows 2) (Binary 2) 2) 24 ∧
    IsLeast (universalSpectrum (Rows 2) (Binary 2) 2) 24 :=
  paper_minima 2 (by decide)

theorem side_eight :
    IsLeast (strategicSpectrum (Rows 3) (Binary 3) 3) 112 ∧
    IsLeast (universalSpectrum (Rows 3) (Binary 3) 3) 112 :=
  paper_minima 3 (by decide)

theorem side_sixteen :
    IsLeast (strategicSpectrum (Rows 4) (Binary 4) 4) 400 ∧
    IsLeast (universalSpectrum (Rows 4) (Binary 4) 4) 448 ∧
    IsGreatest (depths (Rows 4) (Binary 4)) 3 :=
  ⟨(theorem2 4 (by decide)).strategicMin,(theorem2 4 (by decide)).universalMin,
    (theorem2 4 (by decide)).maxDepth⟩

theorem side_sixty_four :
    IsLeast (strategicSpectrum (Rows 6) (Binary 6) 6) 5056 ∧
    IsLeast (universalSpectrum (Rows 6) (Binary 6) 6) 6016 :=
  paper_minima 6 (by decide)

theorem strict_after_eight (d : ℕ) (hd : 4 ≤ d) :
    strategicCount d (2^d) < universalCount d (2^d) := by
  rw [strategicCount, universalCount, ite_eq_right (by omega : d ≠ 2)]
  have hmul := Nat.mul_lt_mul_of_pos_right (show 3 < d by omega)
    (show 0 < d-1 by omega)
  exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hmul _) (Nat.two_pow_pos d)

/-- In every strategic minimizer from side sixteen onwards, a row has
    either one or four allowances. The statement is for raw offsets too. -/
theorem equality_lists {d : ℕ} (hd : 4 ≤ d)
    {a : Rows d → Binary d} {S : Rows d → Finset (Binary d)}
    (hs : physicalSaturated a S) (ht : accepts a S (d-2))
    (hc : (edges a S).card = (2^d)*(2^d+3*(d-1))) (i : Rows d) :
    (S i).card = 1 ∨ (S i).card = 4 := by
  have dim : Module.finrank (ZMod 2) (Binary d) = d := by simp [Binary]
  have side : Fintype.card (Binary d) = 2^d := by simp [Binary,ZMod.card]
  have rows : Fintype.card (Rows d) = 2^d := by simp [Rows]
  have m := rows.trans side.symm
  have hn := nonempty_of_accepts ht
  obtain ⟨u,hz,same⟩ := Ten.normalize a hn
  by_cases h : 1 < (S i).card
  · right
    have hp := (same.accepts_iff _).mp ht
    have hsa := same.saturation.mp hs
    rw [same.edges_eq,edges_card,side] at hc
    have budget := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos d) hc
    rw [← rebase_card S u i]
    have hh : i ∈ special (rebase S u) Finset.univ := by simp [special,rebase_card,h]
    have const : ∀ j ∈ (Finset.univ : Finset (Rows d)), 0 ∈ rebase S u j := fun j _ => hz j
    refine minimizer_four const ((Displacement.actual_saturation m).mp hsa)
      (can_of_accepts ?_ ?_) ?_ ?_ hh
    · rw [dim,rows]; exact le_trans (Nat.sub_le d 2) (Nat.lt_two_pow_self.le)
    · rwa [dim]
    · rwa [dim]
    · rw [Finset.card_univ,rows,dim];exact budget
  · left
    have := Finset.card_pos.mpr (hn i)
    omega

end Primrose
