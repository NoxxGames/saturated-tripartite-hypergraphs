module

public import SharpRank
public import SharpDegrees

@[expose] public section

/-! Pure edge deletions at m = 3u with bijective labels. -/
namespace Primrose.Sharp.Triple
open Finset Ten

abbrev Q := ZMod 3
abbrev V (u : ℕ) := Q × ZMod u
variable {u : ℕ} [NeZero u]

def neutral (_ : V u) : Finset (V u) := {0}

def removeQ (a b c : Q) : Prop :=
  c = a + b ∧ ((a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1))
def keepQ (a b c : Q) : Prop := c = a + b ∧ ¬ removeQ a b c
def oneQ (a b c : Q) : Prop := keepQ a b c ∧ ¬ (a = 0 ∧ b = 0 ∧ c = 0)

local instance decRemove (a b c : Q) : Decidable (removeQ a b c) := by
  unfold removeQ
  infer_instance
local instance decOne (a b c : Q) : Decidable (oneQ a b c) := by
  unfold oneQ keepQ
  infer_instance

def cut : V u → V u → V u → Prop := liftEdge removeQ
def surviving (i j k : V u) := member id neutral i j k ∧ ¬ cut i j k

theorem side (u : ℕ) [NeZero u] : Fintype.card (V u) = 3 * u := by
  rw [Fintype.card_prod, ZMod.card, ZMod.card]

omit [NeZero u] in
theorem neutral_iff (i j k : V u) : member id neutral i j k ↔ k = i + j := by
  simp [member, neutral, offset, sub_eq_iff_eq_add]

omit [NeZero u] in
theorem cut_neutral (i j k : V u) (hc : cut i j k) : member id neutral i j k :=
  (neutral_iff ..).mpr (Prod.ext hc.1.1 hc.2)

omit [NeZero u] in
theorem survive_iff (i j k : V u) : surviving i j k ↔ liftEdge keepQ i j k := by
  rw [surviving, neutral_iff]
  constructor
  · rintro ⟨rfl, hn⟩
    exact ⟨⟨rfl, fun h => hn ⟨h, rfl⟩⟩, rfl⟩
  · rintro ⟨⟨hk, hn⟩, he⟩
    exact ⟨Prod.ext hk he, fun h => hn h.1⟩

theorem damage_degrees (u : ℕ) [NeZero u] :
    Degrees univ (cut (u := u)) (fun i => if i.1 = 0 then 0 else u) := by
  have h := lift_degrees (ZMod u) univ removeQ (fun a => if a = 0 then 0 else 1) (by decide)
  simpa [ite_mul, ZMod.card, cut] using h

open Classical in
private theorem deg (F : V u → V u → Prop) :
    (univ.filter fun p : V u × V u => F p.1 p.2).card = degree univ F := by
  rw [degree, univ_product_univ]

theorem budget (u : ℕ) [NeZero u] : Damage.budget (cut (u := u)) u := by
  have h := damage_degrees u
  refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩
  · rw [deg (cut i), h.row i (mem_univ _)]
    split <;> omega
  · rw [deg (fun i k => cut i j k), h.col j (mem_univ _)]
    split <;> omega
  · rw [deg (fun i j => cut i j k), h.symb k (mem_univ _)]
    split <;> omega

def label (a : Q) : ℤ := if a = 0 then 0 else if a = 1 then 1 else -1

theorem relation : ∀ a b c, keepQ a b c → label a + label b = label c := by
  unfold keepQ
  decide

theorem rank (y z : V u → V u) : ¬ realRank id ∅ y z cut := by
  simp only [realRank, image_empty, sdiff_empty]
  apply outside_span (fun i => label i.1) (fun j => label j.1) (fun k => -label k.1)
    _ (mem_univ (1, 0)) (mem_univ (0, 0)) (mem_univ (0, 0)) (by change label 1 + label 0 + -label 0 ≠ 0; decide)
  intro i _ j _ k _ he
  have hs : surviving i j k := ⟨(neutral_iff ..).mpr he.1, he.2⟩
  rw [relation _ _ _ ((survive_iff ..).mp hs).1, add_neg_cancel]

theorem pattern : ∀ a b c, keepQ a b c →
    (a = 0 ∧ b = 0 ∧ c = 0) ∨
    ((a = 0 ∧ b ≠ 0 ∧ c ≠ 0) ∨ (a ≠ 0 ∧ b = 0 ∧ c ≠ 0) ∨ (a ≠ 0 ∧ b ≠ 0 ∧ c = 0)) := by
  unfold keepQ
  decide

def zeroTriple (p : ZMod u × ZMod u) : V u × V u × V u :=
  ((0, p.1), (0, p.2), (0, p.1 + p.2))

def zeroEdges (u : ℕ) [NeZero u] := univ.image (zeroTriple (u := u))

theorem zero_card (u : ℕ) [NeZero u] : (zeroEdges u).card = u ^ 2 := by
  have inj : Function.Injective (zeroTriple (u := u)) := by
    intro a b h
    exact Prod.ext (congrArg (fun p => p.1.2) h) (congrArg (fun p => p.2.1.2) h)
  rw [zeroEdges, card_image_of_injective _ inj, card_univ, Fintype.card_prod, ZMod.card, sq]

theorem mem_zero (i j k : V u) :
    (i, j, k) ∈ zeroEdges u ↔ surviving i j k ∧ i.1 = 0 ∧ j.1 = 0 ∧ k.1 = 0 := by
  rw [survive_iff, zeroEdges, mem_image]
  constructor
  · rintro ⟨p, _, hp⟩
    obtain ⟨rfl, rfl, rfl⟩ := (show (0, p.1) = i ∧ (0, p.2) = j ∧ (0, p.1+p.2) = k by
      simpa only [zeroTriple, Prod.mk.injEq] using hp)
    exact ⟨⟨by change keepQ 0 0 0; unfold keepQ; decide, rfl⟩, rfl, rfl, rfl⟩
  · rintro ⟨h, hi, hj, hk⟩
    exact ⟨(i.2, j.2), mem_univ _, Prod.ext (Prod.ext hi.symm rfl)
      (Prod.ext (Prod.ext hj.symm rfl) (Prod.ext hk.symm h.2.symm))⟩

theorem zero_vertices (u : ℕ) [NeZero u] :
    (univ.filter fun i : V u => i.1 = 0).card = u := by
  have eq : (univ.filter fun i : V u => i.1 = 0) = ({0} : Finset Q) ×ˢ univ := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [eq, card_product, card_singleton, card_univ, ZMod.card, one_mul]

theorem forced_zero {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {w : V u → V u → V u → K} (hw : UnitOn univ univ univ surviving w)
    {i j k : V u} (he : (i, j, k) ∈ zeroEdges u) : w i j k = 0 := by
  let g := fun i : V u => if i.1 = 0 then (1 : K) else 0
  let f := fun i => g i - 1
  have bal : (∑ a, f a) + (∑ b, g b) + ∑ c, g c = 0 := by
    simp only [f, sum_sub_distrib, g, sum_boole, zero_vertices, sum_const, card_univ, side,
      nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
    ring
  apply hw.forced_zero f g g bal _ (mem_univ _) (mem_univ _) (mem_univ _)
  · obtain ⟨_, hi, hj, hk⟩ := (mem_zero ..).mp he
    simp [f, g, hi, hj, hk]
  intro a _ b _ c _ h
  rcases pattern _ _ _ ((survive_iff ..).mp h).1 with
    ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;>
    simp [f, g, ha, hb, hc]

theorem no_positive (y z : V u → V u) : ¬ Damage.positive id neutral ∅ y z cut := by
  simp only [Damage.positive, image_empty, sdiff_empty]
  rintro ⟨w, hw, hr, hc, hs⟩
  have hu : UnitOn univ univ univ surviving w := by
    refine ⟨?_, hr, hc, hs⟩
    intro i hi j hj k hk
    obtain ⟨pos, zero⟩ := hw i hi j hj k hk
    by_cases he : surviving i j k
    · exact ⟨(pos he).le, fun _ => he⟩
    rw [zero he]
    exact ⟨le_rfl, fun h => (h rfl).elim⟩
  have he : ((0, 0, 0) : V u × V u × V u) ∈ zeroEdges u := by
    exact mem_image.mpr ⟨(0,0), mem_univ _, by simp [zeroTriple]⟩
  have hp := (hw 0 (mem_univ _) 0 (mem_univ _) 0 (mem_univ _)).1 ((mem_zero ..).mp he).1
  exact hp.ne' (forced_zero hu he)

theorem one_degrees (u : ℕ) [NeZero u] :
    Degrees (univ : Finset (V u)) (liftEdge oneQ) (fun _ => 2 * u) := by
  have h := lift_degrees (ZMod u) univ oneQ (fun _ => 2) (by decide)
  simpa [ZMod.card] using h

theorem nonnegative (u : ℕ) [NeZero u] :
    UnitOn (univ : Finset (V u)) univ univ surviving (flat (liftEdge oneQ) (2 * u)) := by
  have hu := flat_unit (one_degrees u) (by have := NeZero.pos u; omega)
  refine ⟨?_, hu.row, hu.col, hu.symb⟩
  intro i hi j hj k hk
  have h := hu.support i hi j hj k hk
  exact ⟨h.1, fun hn => (survive_iff ..).mpr ⟨(h.2 hn).1.1, (h.2 hn).2⟩⟩

theorem counterexample (u : ℕ) [NeZero u] :
    Fintype.card (V u) = 3*u ∧ Damage.budget (cut (u := u)) u ∧
    (zeroEdges u).card = u^2 ∧
    UnitOn (univ : Finset (V u)) univ univ surviving (flat (liftEdge oneQ) (2*u)) ∧
    ∀ y z : V u → V u, legal id neutral ∅ y z ∧
      ¬ realRank id ∅ y z cut ∧ ¬ Damage.positive id neutral ∅ y z cut :=
  ⟨side u, budget u, zero_card u, nonnegative u, fun y z => ⟨by simp [legal], rank y z, no_positive y z⟩⟩

end Primrose.Sharp.Triple
