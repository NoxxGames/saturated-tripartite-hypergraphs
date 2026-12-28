module

public import MatchingPasses

@[expose] public section

/-! # Section 7. An OR restriction on the original physical input bits

A Boolean input assigns one bit to every ordered physical triple. A solver is
constrained on the entire depth-k promise and can return anything outside it.
On the indicated subcube each free bit retains its own position in the input.
-/
namespace Primrose.Bounds
open Finset

abbrev Input (I : Type) := (I × I × I) → Bool

def support {I : Type} (x : Input I) (i j l : I) : Prop := x (i, j, l) = true

variable {I : Type} [Fintype I] [DecidableEq I] {H : I → I → I → Prop} {k : ℕ}

/-- Correctness on the full promise, quantified over *all* Boolean inputs. -/
def correctOn (k : ℕ) (A : Input I → Bool) : Prop :=
  ∀ x : Input I, Host.passes (support x) k →
    (A x = true ↔ ∃ y z : I ≃ I, ∀ i, support x i (y i) (z i))

/-- The free coordinates are original triple positions. -/
noncomputable def missing (H : I → I → I → Prop) : Finset (I × I × I) :=
  univ \ Host.edges H

omit [DecidableEq I] in
theorem mem_edges {p : I × I × I} : p ∈ Host.edges H ↔ H p.1 p.2.1 p.2.2 := by
  classical
  simp only [Host.edges, mem_filter, mem_univ, true_and]

theorem mem_missing {p : I × I × I} : p ∈ missing H ↔ ¬ H p.1 p.2.1 p.2.2 := by
  simp only [missing, mem_sdiff, mem_univ, true_and, mem_edges]

theorem missing_card (H : I → I → I → Prop) :
    (missing H).card = Fintype.card I ^ 3 - (Host.edges H).card := by
  rw [missing, card_univ_sdiff, Fintype.card_prod, Fintype.card_prod, pow_succ, sq, mul_assoc]

/-- All old edges are fixed at one. All absent triples are free, independently. -/
noncomputable def fill (H : I → I → I → Prop) (b : ↥(missing H) → Bool) : Input I :=
  fun p => if hp : p ∈ missing H then b ⟨p, hp⟩ else true

theorem fixed_bit (H : I → I → I → Prop) (b : ↥(missing H) → Bool)
    (p : I × I × I) (hp : p ∈ Host.edges H) : fill H b p = true := by
  exact dite_eq_right (fun h => (mem_sdiff.mp h).2 hp)

theorem free_bit (H : I → I → I → Prop) (b : ↥(missing H) → Bool)
    (p : ↥(missing H)) : fill H b p = b p := by
  exact dite_eq_left p.property

theorem fill_injective (H : I → I → I → Prop) : Function.Injective (fill H) := by
  intro b c h
  funext p
  rw [← free_bit H b p, h, free_bit]

/-- Every Boolean extension belongs to the displayed parametrization. -/
theorem fill_range (H : I → I → I → Prop) :
    Set.range (fill H) = {x : Input I | ∀ p ∈ Host.edges H, x p = true} := by
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    exact fixed_bit H b
  · intro hx
    refine ⟨fun p => x p, ?_⟩
    funext p
    by_cases hp : p ∈ Host.edges H
    · exact (fixed_bit _ _ p hp).trans (hx p hp).symm
    · exact free_bit H (fun q => x q) ⟨p, mem_sdiff.mpr ⟨mem_univ _, hp⟩⟩

theorem all_zero_support (H : I → I → I → Prop) :
    support (fill H (fun _ => false)) = H := by
  funext i j l
  apply propext
  by_cases h : H i j l
  · exact iff_of_true (fixed_bit H _ _ (mem_edges.mpr h)) h
  · have hp : (i, j, l) ∈ missing H := mem_missing.mpr h
    exact iff_of_false (by rw [support, fill, dite_eq_left hp]; decide) h

/-- Semantic version for every original input agreeing on present edges.
For a nonempty extension, the matching for one insertion survives as a
matching of the whole extension. -/
theorem extension_promise (hs : Host.sat H) (hk : Host.passes H k)
    (x : Input I) (hfixed : ∀ p ∈ Host.edges H, x p = true) :
    Host.passes (support x) k ∧
    ((∃ y z : I ≃ I, ∀ i, support x i (y i) (z i)) ↔ ∃ p ∈ missing H, x p = true) := by
  have present : ∀ i j l, H i j l → support x i j l :=
    fun i j l h => hfixed (i, j, l) (mem_edges.mpr h)
  by_cases h : ∃ p ∈ missing H, x p = true
  · have hm : ∃ y z : I ≃ I, ∀ i, support x i (y i) (z i) := by
      obtain ⟨⟨i, j, l⟩, hp, hon⟩ := h
      obtain ⟨y, z, hr⟩ := hs.2 i j l (mem_missing.mp hp)
      refine ⟨y, z, fun r => ?_⟩
      rcases hr r with old | ⟨eqi, eqj, eql⟩
      · exact present _ _ _ old
      · rw [support, eqj, eql, eqi]
        exact hon
    exact ⟨matching_passes hm k, iff_of_true hm h⟩
  · have he : support x = H := by
      funext i j l
      exact propext ⟨fun hx => by
        by_contra hn
        exact h ⟨(i, j, l), mem_missing.mpr hn, hx⟩, present i j l⟩
    rw [he]
    exact ⟨hk, iff_of_false hs.1 h⟩

/-- Restricting any solver correct on the depth-k promise gives OR on exactly
m³ - |H| bits. There is no replication, identification or negation of free
coordinates. The entire cube is promised, including its all-zero vertex. -/
theorem or_restriction (hs : Host.sat H) (hk : Host.passes H k)
    (A : Input I → Bool) (hA : correctOn k A) :
    (missing H).card = Fintype.card I ^ 3 - (Host.edges H).card ∧
    Function.Injective (fill H) ∧
    Set.range (fill H) = {x : Input I | ∀ p ∈ Host.edges H, x p = true} ∧
    ∀ b : ↥(missing H) → Bool,
      (∀ p ∈ Host.edges H, fill H b p = true) ∧
      (∀ p : ↥(missing H), fill H b p = b p) ∧
      Host.passes (support (fill H b)) k ∧
      A (fill H b) = decide (∃ p, b p = true) := by
  refine ⟨missing_card H, fill_injective H, fill_range H, fun b =>
    ⟨fixed_bit H b, free_bit H b, ?_⟩⟩
  obtain ⟨hp, h⟩ := extension_promise hs hk (fill H b) (fixed_bit H b)
  refine ⟨hp, ?_⟩
  rw [Bool.eq_iff_iff, decide_eq_true_eq, hA _ hp, h]
  constructor
  · rintro ⟨p, hmem, hon⟩
    exact ⟨⟨p, hmem⟩, (free_bit H b ⟨p, hmem⟩).symm.trans hon⟩
  · rintro ⟨p, hon⟩
    exact ⟨p, p.property, (free_bit H b p).trans hon⟩

end Primrose.Bounds
