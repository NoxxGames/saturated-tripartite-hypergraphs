module

public import LowerFamilies

@[expose] public section

/-! Sharp integer thresholds, with a slope theorem over any Archimedean
linearly ordered field. No scalar field is imposed on the finite group.
A threshold must work for every permitted chart, hence in particular it
must work when rows have the same names as the group elements. -/

namespace Primrose
open Finset Ten SignedPart SignedPart.Lift SignedPart.Lift.Pattern

namespace Threshold

/-- The full claim includes the unit test, as in Theorem 13. -/
def result {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    [AddCommGroup V] (a : I → V) (S : I → Finset V) (R : I → V → V → Prop) : Prop :=
  Nonempty (whole a (fun _ => {0}) R ≃+ ℤ × ℤ × V) ∧
  Nonempty (whole a S R ≃+ ℤ × ℤ × (V ⧸ generated S univ)) ∧
  (unit a S R ↔ target a ∈ generated S univ)

/-- Uniform guarantee, over all eligible physical rows and groups, for
an arbitrary predicate on budget u and side m. A false flag asks only
for the signed criterion. -/
def Works (full bijective : Bool) (range : ℕ → ℕ → Prop) : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    [AddCommGroup V] (a : I → V) (S : I → Finset V) (R : I → V → V → Prop)
    (u : ℕ), Fintype.card I = Fintype.card V → (∀ i, 0 ∈ S i) →
    Damage.budget R u → 2 ≤ u → range u (Fintype.card V) →
    (if bijective then Function.Bijective a else Fintype.card V - (univ.image a).card ≤ u-1) →
    if full then result a S R else (unit a S R ↔ target a ∈ generated S univ)

theorem works_upper (full bijective : Bool) : Works full bijective (fun u m => 4*u-1 ≤ m) := by
  intro I V fi fv di dv g a S R u card h0 hu lo size b
  have miss : Fintype.card V - (univ.image a).card ≤ u-1 := by
    cases bijective
    · exact b
    · have hb : Function.Bijective a := b
      rw [card_image_of_injective _ hb.1, card_univ,card,Nat.sub_self]
      exact Nat.zero_le _
  have h := theorem13 card h0 hu lo size miss
  cases full
  · exact h.2.2
  · exact h

theorem restrict {full bijective : Bool} {p q : ℕ → ℕ → Prop}
    (h : Works full bijective p) (sub : ∀ u m, 2 ≤ u → q u m → p u m) :
    Works full bijective q := by
  intro I V fi fv di dv g a S R u card h0 hu lo size b
  exact h I V a S R u card h0 hu lo (sub _ _ lo size) b

theorem force {full bijective : Bool} {p : ℕ → ℕ → Prop} (h : Works full bijective p)
    {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] [AddCommGroup V]
    {a : I → V} {S : I → Finset V} {R : I → V → V → Prop} {u : ℕ}
    (card : Fintype.card I = Fintype.card V) (h0 : ∀ i, 0 ∈ S i)
    (hu : Damage.budget R u) (lo : 2 ≤ u) (size : p u (Fintype.card V))
    (b : if bijective then Function.Bijective a else Fintype.card V - (univ.image a).card ≤ u-1)
    (ok : target a ∈ generated S univ) : unit a S R := by
  have z := h I V a S R u card h0 hu lo size b
  cases full
  · exact z.mpr ok
  · exact z.2.2.mpr ok

theorem excludes3 {full bijective : Bool} {p : ℕ → ℕ → Prop} (h : Works full bijective p)
    {s : ℕ} (hs : 2 ≤ s) (he : Even s) : ¬ p s (3*s) := by
  let : NeZero s := ⟨by omega⟩
  intro good
  obtain ⟨size,bij,h0,hu,ok,no,_⟩ := bijective_three s hs he
  refine no (force h rfl h0 hu hs (by rwa [size]) ?_ ok)
  cases bijective
  · change Fintype.card _ - _ ≤ _
    rw [card_image_of_injective _ bij.1,card_univ,Nat.sub_self]
    exact Nat.zero_le _
  · exact bij

theorem excludes4 {full : Bool} {p : ℕ → ℕ → Prop} (h : Works full false p)
    {s : ℕ} (hs : 5 ≤ s) : ¬ p (s+1) (4*s) := by
  let : NeZero s := ⟨by omega⟩
  intro good
  obtain ⟨size,miss,h0,hu,ok,no,_⟩ := growing_four s hs
  have sz : Fintype.card (Board (ZMod 4) s) = 4*s := by omega
  refine no (force h rfl h0 hu (by omega) (by rwa [sz]) ?_ ok)
  exact miss.le

/-- The C in m ≥ 4u+C is an integer. -/
theorem constant (full : Bool) :
    IsLeast {C : ℤ | Works full false (fun u m => (4:ℤ)*u+C ≤ m)} (-1) := by
  constructor
  · refine restrict (works_upper full false) (q := fun u m => (4:ℤ)*u+(-1) ≤ m) ?_
    intro u m hu h
    change (4:ℤ)*u+(-1) ≤ m at h
    omega
  · intro C h
    change Works full false (fun u m => (4:ℤ)*u+C ≤ m) at h
    by_contra! bad
    exact excludes3 h (s:=2) le_rfl (by decide) (by

      omega)

/-- At budget two the exact cutoff is seven even though the excluded
side-six example has bijective baselines. -/
theorem cutoff (full bijective : Bool) :
    IsLeast {m₀ : ℕ | Works full bijective (fun u m => u=2 ∧ m₀ ≤ m)} 7 := by
  constructor
  · refine restrict (works_upper full bijective) (q := fun u m => u=2 ∧ 7 ≤ m) ?_
    rintro u m _ ⟨rfl,hm⟩
    exact hm
  · intro m h
    change Works full bijective (fun u n => u=2 ∧ m ≤ n) at h
    by_contra! bad
    exact excludes3 h (s:=2) le_rfl (by decide) ⟨rfl,by omega⟩

section Slopes
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Archimedean F]

def slope (F : Type) [Field F] [LinearOrder F] (full bijective : Bool) : Set F :=
  {c | ∃ b : F, Works full bijective (fun u m => c*(u:F)+b ≤ m)}

theorem upper (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (full bijective : Bool) :
    (4:F) ∈ slope F full bijective := by
  refine ⟨0,restrict (works_upper full bijective) ?_⟩
  intro u m _ hp
  rw [add_zero] at hp
  have h : 4*u ≤ m := by exact_mod_cast hp
  omega

theorem optimal (full : Bool) : IsLeast (slope F full false) 4 := by
  refine ⟨upper F full false,?_⟩
  rintro c ⟨b,h⟩
  by_contra! n
  obtain ⟨k,hk⟩ := exists_nat_gt ((b+c)/(4-c))
  have pos : 0 < 4-c := by linarith
  have kg : (b+c)/(4-c) < ((k+5:ℕ):F) := lt_of_lt_of_le hk (by exact_mod_cast Nat.le_add_right k 5)
  have he := (div_lt_iff₀ pos).mp kg
  apply excludes4 h (s:=k+5) (by omega)

  push_cast
  push_cast at he
  linarith

theorem bijective_lower {full : Bool} {c : F} (h : c ∈ slope F full true) : 3 ≤ c := by
  obtain ⟨b,h⟩ := h
  by_contra! n
  obtain ⟨k,hk⟩ := exists_nat_gt (b/(3-c))
  have pos : 0 < 3-c := by linarith
  have kg : b/(3-c) < (↑(2*(k+1):ℕ):F) := lt_of_lt_of_le hk (by exact_mod_cast (show k ≤ 2*(k+1) by omega))
  have he := (div_lt_iff₀ pos).mp kg
  apply excludes3 h (s:=2*(k+1)) (by omega) (by simp)

  push_cast
  push_cast at he
  linarith

end Slopes
end Threshold

/-- Theorem 17, slopes stated over arbitrary Archimedean linearly ordered
fields and integer offsets under the two guarantees in section 8. -/
theorem theorem17 (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Archimedean F]
    (full : Bool) :
    IsLeast (Threshold.slope F full false) 4 ∧
    IsLeast {C : ℤ | Threshold.Works full false (fun u m => (4:ℤ)*u+C ≤ m)} (-1) ∧
    (4:F) ∈ Threshold.slope F full true ∧
    (∀ c ∈ Threshold.slope F full true, (3:F) ≤ c) ∧
    IsLeast {n : ℕ | Threshold.Works full false (fun u m => u=2 ∧ n ≤ m)} 7 :=
  ⟨Threshold.optimal full, Threshold.constant full, Threshold.upper F full true,
    fun _ h => Threshold.bijective_lower h,Threshold.cutoff full false⟩

end Primrose
