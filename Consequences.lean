module

public import Corollaries

@[expose] public section

namespace Primrose
open Ten

/-- A direct use of both minima. From d = 4 on, an extremal strategic board
    has a legal history of length at most d-2 with no signed solution. The
    very same history still has a strictly positive rational solution. -/
theorem separation (d : ℕ) (hd : 4 ≤ d) :
    ∃ (a : Rows d → Binary d) (S : Rows d → Finset (Binary d)),
      physicalSaturated a S ∧
      (edges a S).card = 2^d * (2^d + 3 * (d-1)) ∧ completePairs a S ∧
      (∀ k < d-1, accepts a S k) ∧ ¬ accepts a S (d-1) ∧
      positiveThrough a S (d-2) ∧
      ∃ (T : Finset (Rows d)) (y z : Rows d → Binary d),
        T.card ≤ d-2 ∧ legal a S T y z ∧ ¬ signed a S T y z := by
  have th := theorem2 d (by omega)
  obtain ⟨a,S,⟨hs,hsize,hpair,⟨acc,rej⟩,pos⟩,_⟩ := th.strategicWitness
  have hn : ¬ everySigned a S (d-2) := by
    intro h
    have lb := th.universalMin.2 (show (edges a S).card ∈ universalSpectrum (Rows d) (Binary d) d
      from ⟨a,S,hs,h,rfl⟩)
    rw [hsize] at lb
    exact (not_le.mpr (strict_after_eight d hd)) lb
  rw [strategicCount,ite_eq_right (show d ≠ 2 by omega)] at hsize
  refine ⟨a,S,hs,hsize,hpair,acc,rej,pos,?_⟩
  by_contra h
  apply hn
  intro k hk T hT y z legal
  by_contra nos
  exact h ⟨T,y,z,hT.trans_le hk,legal,nos⟩

/-- Pinning no triples at t=1 really is within the domain of Lemma 10. -/
theorem one_special {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    [AddCommGroup V] {a : I → V} {S : I → Finset V}
    (hs : physicalSaturated a S) (hz : ∀ i, 0 ∈ S i)
    (hc : (special S Finset.univ).card = 1)
    (hsig : allSigned a S 0)
    (i : I) (hi : i ∈ special S Finset.univ) :
    AddSubgroup.closure (S i : Set V) = ⊤ :=
  lemma10_physical hz hs (by rw [hc];exact hsig) hi

/-- Count statement with all quantifiers unpacked at side sixteen. -/
theorem sixteen_witness :
    ∃ (a : Fin 16 → Binary 4) (S : Fin 16 → Finset (Binary 4)),
      physicalSaturated a S ∧
      (edges a S).card = 400 ∧ completePairs a S ∧
      (∀ k < 3, accepts a S k) ∧ ¬ accepts a S 3 ∧ positiveThrough a S 2 ∧
      ∃ (T : Finset (Fin 16)) (y z : Fin 16 → Binary 4),
        T.card ≤ 2 ∧ legal a S T y z ∧ ¬ signed a S T y z :=
  separation 4 (by decide)

end Primrose
