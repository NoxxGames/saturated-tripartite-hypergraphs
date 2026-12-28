module

public import SharpKlein

@[expose] public section

/-! Odd r. A three-cycle on the nonzero quotient labels fixes the pins'
quotient. Doubling on the second coordinate is a permutation. -/
namespace Primrose.Sharp.Klein.OddCase
open Finset Ten

def step (a : Q) : Q := (a.2, a.1 + a.2)

theorem cycle : step (1, 0) = (0, 1) ∧ step (0, 1) = (1, 1) ∧
    step (1, 1) = (1, 0) ∧ step 0 = 0 := by decide

variable {r : ℕ} [NeZero r]

def neutral (_ : V r) : Finset (V r) := {0}
def y (i : V r) : V r := (step i.1, i.2)
def z (i : V r) : V r := i + y i

omit [NeZero r] in
theorem y_inj : Function.Injective (y (r := r)) := by
  have h : ∀ a b, step a = step b → a = b := by decide
  intro i j he
  have eq := congrArg Prod.snd he
  exact Prod.ext (h i.1 j.1 (congrArg Prod.fst he)) eq

omit [NeZero r] in
theorem z_inj (hr : Odd r) : Function.Injective (z (r := r)) := by
  have h : ∀ a b, a + step a = b + step b → a = b := by decide
  have unit : IsUnit ((2 : ℕ) : ZMod r) :=
    (ZMod.isUnit_iff_coprime 2 r).mpr (Nat.coprime_two_left.mpr hr)
  intro i j he
  refine Prod.ext (h i.1 j.1 (congrArg Prod.fst he)) (unit.mul_left_cancel ?_)
  rw [Nat.cast_two, two_mul, two_mul]
  exact congrArg Prod.snd he

omit [NeZero r] in
theorem pinned_values (i : ZMod r) :
    y (0, i) = (0, i) ∧ z (0, i) = (0, 2 * i) := by
  simp [y, z, cycle.2.2.2, two_mul]

omit [NeZero r] in
theorem full (hr : Odd r) (T : Finset (V r)) : legal id neutral T y z := by
  refine ⟨y_inj.injOn, (z_inj hr).injOn, fun i _ => ?_⟩
  simp [z, neutral, offset]

private theorem preserves (f : V r → V r) (hinj : Function.Injective f)
    (hz : ∀ i, (f (0, i)).1 = 0) : (pins r).image f = pins r := by
  apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ hinj])
  intro x hx
  obtain ⟨⟨a, i⟩, hi, rfl⟩ := mem_image.mp hx
  obtain rfl : a = 0 := (mem_pins _).mp hi
  exact (mem_pins _).mpr (hz i)

theorem placement (hr : Odd r) : Placement r neutral y z := by
  refine ⟨fun _ => mem_singleton_self _, full hr _, preserves y y_inj ?_,
    preserves z (z_inj hr) ?_, fun _ _ => rfl⟩
  · intro i
    rw [(pinned_values i).1]
  · intro i
    rw [(pinned_values i).2]

theorem completion (hr : Odd r) :
    legal id neutral (X r) y z ∧ (X r).image y = X r ∧ (X r).image z = X r := by
  have h := placement hr
  refine ⟨full hr _, ?_, ?_⟩
  · rw [← survivor, image_sdiff _ _ y_inj,
      image_univ_of_surjective (Finite.injective_iff_bijective.mp y_inj).2, h.col]
  · rw [← survivor, image_sdiff _ _ (z_inj hr),
      image_univ_of_surjective (Finite.injective_iff_bijective.mp (z_inj hr)).2, h.symb]

theorem counterexample (hr : Odd r) :
    Fintype.card (V r) = 4*r ∧ (pins r).card = r ∧
    Placement r neutral y z ∧ legal id neutral (X r) y z ∧
    (X r).image y = X r ∧ (X r).image z = X r ∧
    Damage.positive id neutral (pins r) y z Damage.empty ∧
    ¬ realRank id (pins r) y z Damage.empty :=
  ⟨side r, pin_size r, placement hr, (completion hr).1, (completion hr).2.1,
    (completion hr).2.2, (placement hr).positive, (placement hr).rank⟩

end Primrose.Sharp.Klein.OddCase
