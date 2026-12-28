module

public import Presentation

@[expose] public section

namespace Primrose
open Finset Ten SignedPart

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V] {a : I → V} {S : I → Finset V} {T : Finset I}
  {y z : I → V} {R : I → V → V → Prop} {u : ℕ}

/-- The oriented neutral and full integral presentations behind Lemma 5.
Pinned indices are killed in the free group and the corresponding triples
are absent. No assumption on a signed solution is used here. -/
theorem lemma5_presentations (h0 : ∀ i, 0 ∈ S i) (e : I ≃ V) (b : I)
    (ha : ∀ i, i ≠ b → a i = e i) (_hleg : legal a S T y z)
    (hu : Damage.budget R u) (hm : 4*T.card+3*u+3 ≤ Fintype.card V)
    (hm' : 4*(T.card+u) < Fintype.card V) :
    Nonempty (Presentation T y z (Live a (fun _ => {0}) T y z R) ≃+ ℤ × ℤ × V) ∧
    Nonempty (Presentation T y z (Live a S T y z R) ≃+
      ℤ × ℤ × (V ⧸ generated S (univ \ T))) := by
  have card := Fintype.card_congr e
  have room : 2*T.card < Fintype.card V := by omega
  refine ⟨presentation_neutral ?_ card room, presentation ?_ card room⟩
  · exact regular_of_near (fun _ => mem_singleton_self _) e b ha hu hm hm'
  · exact regular_of_near h0 e b ha hu hm hm'

end Primrose
