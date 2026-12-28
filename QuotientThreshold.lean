module

public import LastQuotient
public import SignedThreshold

@[expose] public section

/-! The full-presentation threshold holds even for the conclusion on
the abstract quotient alone, omitting the requirement on the signed unit. -/
namespace Primrose
open Finset Ten SignedPart SignedPart.Lift SignedPart.Lift.Pattern

/-- The precise m=4u-4 witness, with an attained degree-u vertex. -/
theorem growing_four_exact (s : ℕ) [NeZero s] (hs : 5 ≤ s) :
    let a := four.base (s:=s) change4
    let S : Four s → Finset (Four s) := four.lists
    let R := lastR s
    Fintype.card (Four s) = 4*(s+1)-4 ∧
    Fintype.card (Four s) - (univ.image a).card = s ∧
    (∀ i, 0 ∈ S i) ∧ Damage.budget R (s+1) ∧ ¬Damage.budget R s ∧
    target a ∈ generated S univ ∧ ¬unit a S R ∧
    Damage.positive a S ∅ (fun _ => 0) (fun _ => 0) R ∧
    Nonempty (whole a S R ≃+ ℤ × ℤ × ZMod s) ∧
    ¬Nonempty (whole a S R ≃+ ℤ × ℤ × (Four s ⧸ generated S univ)) :=
  ⟨(growing_four s hs).1,missing4,fun _ => mem_insert_self _ _,
    (last_exact hs).1,(last_exact hs).2,four_charge,last_fail hs,last_positive hs,
    last_quotient hs,last_wrong hs⟩

namespace Threshold

/-- No assertion about a specified map, neutral presentation or signed
demands is made in Only. It asks just for this abstract isomorphism. -/
def Only (range : ℕ → ℕ → Prop) : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    [AddCommGroup V] (a : I → V) (S : I → Finset V) (R : I → V → V → Prop)
    (u : ℕ), Fintype.card I = Fintype.card V → (∀ i, 0 ∈ S i) →
    Damage.budget R u → 2 ≤ u → range u (Fintype.card V) →
    Fintype.card V - (univ.image a).card ≤ u-1 →
    Nonempty (whole a S R ≃+ ℤ × ℤ × (V ⧸ generated S univ))

theorem only_upper {r : ℕ → ℕ → Prop} (h : ∀ u m, 2 ≤ u → r u m → 4*u-1 ≤ m) :
    Only r := by
  intro I V _ _ _ _ _ a S R u card h0 hu lo hr few
  exact (theorem13 card h0 hu lo (h _ _ lo hr) few).2.1

theorem only_six {r : ℕ → ℕ → Prop} (h : Only r) : ¬ r 2 6 := by
  intro hr
  obtain ⟨size,bij,h0,hu,_⟩ := bijective_three 2 le_rfl (by decide)
  apply excludes_full_three (s:=2) le_rfl (by decide)
  refine h _ _ _ _ _ 2 rfl h0 hu le_rfl (by rw [size];exact hr) ?_
  rw [card_image_of_injective _ bij.1,card_univ,Nat.sub_self]
  exact Nat.zero_le _

theorem only_large {r : ℕ → ℕ → Prop} (h : Only r) {s : ℕ} (hs : 5 ≤ s) :
    ¬ r (s+1) (4*s) := by
  let : NeZero s := ⟨by omega⟩
  intro hr
  obtain ⟨size,miss,h0,hu,_,_,_,_,_,no⟩ := growing_four_exact s hs
  exact no (h _ _ _ _ _ _ rfl h0 hu (by omega)
    (by rw [size,show 4*(s+1)-4=4*s by omega];exact hr) miss.le)

end Threshold

theorem theorem17_abstract (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Archimedean F] :
    IsLeast {c : F | ∃ b : F, Threshold.Only (fun u m => c*(u:F)+b ≤ m)} 4 ∧
    IsLeast {C : ℤ | Threshold.Only (fun u m => (4:ℤ)*u+C ≤ m)} (-1) := by
  refine ⟨⟨⟨0,?_⟩,?_⟩,⟨?_,?_⟩⟩
  · apply Threshold.only_upper
    intro u m _ hp
    rw [add_zero] at hp
    have h : 4*u ≤ m := by exact_mod_cast hp
    omega
  · rintro c ⟨b,h⟩
    by_contra! n
    obtain ⟨k,hk⟩ := exists_nat_gt ((b+c)/(4-c))
    have pos : 0 < 4-c := by linarith
    have kg : (b+c)/(4-c) < ((k+5:ℕ):F) := lt_of_lt_of_le hk (by exact_mod_cast Nat.le_add_right k 5)
    have he := (div_lt_iff₀ pos).mp kg
    apply Threshold.only_large h (s:=k+5) (by omega)
    push_cast
    push_cast at he
    linarith
  · refine Threshold.only_upper (r:=fun u m => (4:ℤ)*u+(-1) ≤ m) ?_
    intro u m _ h
    omega
  · intro C h
    change Threshold.Only (fun u m => (4:ℤ)*u+C ≤ m) at h
    by_contra! low
    exact Threshold.only_six h (by omega)

end Primrose
