module

public import Theorem2

@[expose] public section

/-!
# Section 7, the two side-16 systems on the named vertices

The four coordinates of V are written from least to most significant.
All three parts use the same labels. The two tables below are literal
offsets, not absolute displacements.
-/

namespace Primrose.Scaling.Side16
open Finset Ten Module

abbrev F := ZMod 2
abbrev V := F × F × F × F

def v (n : ℕ) : V := (n, (n / 2 : ℕ), (n / 4 : ℕ), (n / 8 : ℕ))

theorem side : Fintype.card V = 16 := by simp [V, F, ZMod.card]

theorem dim : finrank (ZMod 2) V = 4 := by simp [V, F]

/-- The binary labels 0 through 15 give each of the 16 vertices once. -/
theorem labels : Function.Bijective (fun i : Fin 16 => v i.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_fin, side]⟩
  let readBits := fun x : V => x.1.val + 2 * x.2.1.val + 4 * x.2.2.1.val + 8 * x.2.2.2.val
  have h : ∀ i : Fin 16, readBits (v i.val) = i.val := by unfold readBits; decide
  intro i j hij
  exact Fin.ext ((h i).symm.trans ((congrArg readBits hij).trans (h j)))

def active : Finset V := {v 4, v 1, v 2}

def base (i : V) : V := if i = 0 then v 12 else i

def strategic (i : V) : Finset V :=
  if i = v 4 then {0, v 4, v 1, v 9}
  else if i = v 1 then {0, v 4, v 2, v 10}
  else if i = v 2 then {0, v 4, v 3, v 11}
  else {0}

def universal (i : V) : Finset V :=
  if i ∈ active then {0, v 4, v 1, v 2, v 11} else {0}

theorem unchanged (i : V) (hi : i ≠ 0) : base i = Equiv.refl V i := ite_eq_right hi

theorem base_target : target base = v 12 := by
  have sum0 : (∑ i : V, i) = 0 := Placement.sum_vectors (by rw [dim]; decide)
  have h (i : V) : base i = i + (if i = 0 then v 12 else 0) := by
    by_cases hi : i = 0 <;> simp [hi, base]
  unfold target
  simp_rw [h]
  rw [sum_add_distrib, sum0, zero_add, ZModModule.neg_eq_self]
  simp

variable {S : V → Finset V}

theorem zero_allowed (hS : S = strategic ∨ S = universal) (i : V) : 0 ∈ S i := by
  rcases hS with rfl | rfl
  · unfold strategic
    split_ifs <;> simp
  · unfold universal
    split <;> simp

theorem positive (hS : S = strategic ∨ S = universal) : positiveThrough base S 2 :=
  positive_through_replacement (Equiv.refl V) 0 unchanged (zero_allowed hS) 2 (by rw [side]; decide)

section Pins

def pins : Finset V := {v 4, v 1}
def col (i : V) : V := if i = v 4 then 0 else v 1
def sym (s i : V) : V := if i = v 4 then v 4 else s

theorem pins_card : pins.card = 2 := by decide

/-- The value s is the second symbol. The actual choice is 2 and
the alternate choice is 0. Its offset happens to equal its symbol. -/
theorem pinCoordinates (s : V) :
    col (v 4) = v 0 ∧ sym s (v 4) = v 4 ∧ col (v 1) = v 1 ∧ sym s (v 1) = s ∧
    offset base (v 4) (col (v 4)) (sym s (v 4)) = 0 ∧
    offset base (v 1) (col (v 1)) (sym s (v 1)) = s := by
  have h : sym s (v 1) = s := ite_eq_right (by decide)
  refine ⟨by decide, ite_eq_left rfl, by decide, h, ?_, ?_⟩
  · rw [show sym s (v 4) = v 4 from ite_eq_left rfl]
    decide
  · rw [h, offset, show col (v 1) = v 1 by decide, show base (v 1) = v 1 by decide,
      sub_sub, ZModModule.add_self, sub_zero]

private theorem injPins (f : V → V) (h : f (v 4) ≠ f (v 1)) :
    Set.InjOn f (pins : Set V) := by
  intro x hx y hy he
  simp only [mem_coe, pins, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact (h he).elim
  · exact (h he.symm).elim
  · rfl

theorem legalPins (hS : S = strategic ∨ S = universal) {s : V} (hs : s = v 2 ∨ s = v 0) :
    legal base S pins col (sym s) := by
  refine ⟨injPins _ (by decide), injPins _ ?_, ?_⟩
  · rcases hs with rfl | rfl <;> decide
  intro i hi
  simp only [pins, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl <;> rcases hS with rfl | rfl <;> rcases hs with rfl | rfl <;> decide

theorem pinCharge (s : V) :
    target base - (∑ i ∈ pins, offset base i (col i) (sym s i)) = v 12 - s := by
  obtain ⟨_, _, _, _, h4, h1⟩ := pinCoordinates s
  rw [base_target, pins, sum_pair (by decide : v 4 ≠ v 1), h4, h1, zero_add]

theorem namedCharges :
    target base - (∑ i ∈ pins, offset base i (col i) (sym (v 2) i)) = v 14 ∧
    target base - (∑ i ∈ pins, offset base i (col i) (sym (v 0) i)) = v 12 := by
  rw [pinCharge, pinCharge]
  decide

/-- The sum of the low two bits. -/
def lowParity : V →+ F := AddMonoidHom.mk' (fun x : V => x.1 + x.2.1) (by
  intro x y
  change (x.1 + y.1) + (x.2.1 + y.2.1) = x.1 + x.2.1 + (y.1 + y.2.1)
  ac_rfl)

theorem survivingParity : generated strategic (univ \ pins) ≤ lowParity.ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro x ⟨i, hi, hx⟩
  have hn := (mem_sdiff.mp hi).2
  simp only [pins, mem_insert, mem_singleton, not_or] at hn
  rw [strategic, ite_eq_right hn.1, ite_eq_right hn.2] at hx
  change lowParity x = 0
  split at hx
  · simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · rw [mem_singleton.mp hx, map_zero]

theorem actualObstruction : ¬ signed base strategic pins col (sym (v 2)) := by
  intro hs
  have h := signed_charge (legalPins (Or.inl rfl) (Or.inl rfl)) hs
  rw [pinCharge, show v 12 - v 2 = v 14 by decide] at h
  exact (show lowParity (v 14) ≠ 0 by decide) (survivingParity h)

private theorem fromSurvivor {s : V} (hS : S = strategic ∨ S = universal)
    (hs : s = v 2 ∨ s = v 0) (h : v 12 - s ∈ lin (S (v 2))) :
    signed base S pins col (sym s) := by
  apply signed_of_space (Equiv.refl V) 0 unchanged (zero_allowed hS) (legalPins hS hs)
    (by rw [pins_card, side]; decide)
  rw [pinCharge]
  apply Submodule.span_mono _ h
  intro x hx
  exact ⟨v 2, mem_sdiff.mpr ⟨mem_univ _, by decide⟩, hx⟩

theorem universalActual : signed base universal pins col (sym (v 2)) := by
  apply fromSurvivor (Or.inr rfl) (Or.inl rfl)
  rw [show v 12 - v 2 = v 4 + v 1 + v 11 by decide]
  exact (lin _).add_mem ((lin _).add_mem (Submodule.subset_span (by decide))
    (Submodule.subset_span (by decide))) (Submodule.subset_span (by decide))

theorem alternateSigned (hS : S = strategic ∨ S = universal) :
    signed base S pins col (sym (v 0)) := by
  apply fromSurvivor hS (Or.inr rfl)
  rcases hS with rfl | rfl
  · rw [show v 12 - v 0 = v 4 + v 3 + v 11 by decide]
    exact (lin _).add_mem ((lin _).add_mem (Submodule.subset_span (by decide))
      (Submodule.subset_span (by decide))) (Submodule.subset_span (by decide))
  · rw [show v 12 - v 0 = v 4 + v 1 + v 2 + v 11 by decide]
    exact (lin _).add_mem ((lin _).add_mem ((lin _).add_mem (Submodule.subset_span (by decide))
      (Submodule.subset_span (by decide))) (Submodule.subset_span (by decide)))
      (Submodule.subset_span (by decide))

/-- All four residues have strictly positive rational margins.
Only the strategic system with second symbol 2 lacks signed margins. -/
theorem namedPins (hS : S = strategic ∨ S = universal) {s : V} (hs : s = v 2 ∨ s = v 0) :
    legal base S pins col (sym s) ∧
    fractional true base S (univ \ pins) (univ \ pins.image col) (univ \ pins.image (sym s)) ∧
    (signed base S pins col (sym s) ↔ S = universal ∨ s = v 0) := by
  have hl := legalPins hS hs
  refine ⟨hl, positive hS pins pins_card.le _ _ hl, ?_⟩
  constructor
  · intro h
    rcases hS with rfl | rfl
    · rcases hs with rfl | rfl
      · exact (actualObstruction h).elim
      · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · rcases hs with rfl | rfl
      · exact universalActual
      · exact alternateSigned (Or.inr rfl)
    · exact alternateSigned hS

end Pins

section Tables

/-- The four ordered switches of the every-history fixture. -/
def switches16 : Fin 4 → V := ![v 4, v 1, v 2, v 11]

theorem independent : LinearIndependent F switches16 := by
  have test : ∀ a b c d : F, a • v 4 + b • v 1 + c • v 2 + d • v 11 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by decide
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  rw [Fin.sum_univ_four] at hg
  obtain ⟨ha, hb, hc, hd⟩ := test (g 0) (g 1) (g 2) (g 3) hg
  have hi : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl <;> assumption

noncomputable def namedBasis : Basis (Fin 4) F V :=
  basisOfLinearIndependentOfCardEqFinrank independent (by rw [Fintype.card_fin, dim])

theorem namedSwitches : switches namedBasis = {v 4, v 1, v 2, v 11} := by
  rw [switches, namedBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  decide

theorem universalTable : basisRows active (switches namedBasis) = universal := by
  rw [namedSwitches]
  rfl

theorem universalSaturated : saturated universal univ (v 12) := by
  have h := basisRows_saturated active namedBasis (by decide) (by decide)
  have hsum : (∑ x ∈ switches namedBasis, x) = v 12 := by rw [namedSwitches]; decide
  rwa [universalTable, hsum] at h

theorem universalSpan (T : Finset V) (hT : T.card ≤ 2) : space universal (univ \ T) = ⊤ := by
  rw [← universalTable]
  exact basisRows_residual active namedBasis (by decide) T hT (by decide)

/-- The third selector is 11, which exchanges 3 and 11 in its list.
The three selectors then add to 8 as required by the strategic frame. -/
private def selector (i : V) : V := if i = v 4 then v 1 else if i = v 1 then v 2 else v 11

private def high : V →ₗ[F] F :=
  (LinearMap.snd F F F).comp
    ((LinearMap.snd F F (F × F)).comp (LinearMap.snd F F (F × F × F)))

private def height : V →ₗ[F] F :=
  (LinearMap.fst F F F).comp
    ((LinearMap.snd F F (F × F)).comp (LinearMap.snd F F (F × F × F)))

private def dual (i : V) : V →ₗ[F] F :=
  if i = v 4 then LinearMap.fst F F (F × F × F) + high
  else if i = v 1 then
    (LinearMap.fst F F (F × F)).comp (LinearMap.snd F F (F × F × F)) + high
  else high

private def namedFrame : Strategic.Frame V V where
  rows := active
  a := v 4
  g := selector
  count := by rw [dim]; decide
  many := by decide
  height := ⟨height, by decide, by decide⟩
  test := by
    have h : ∀ i ∈ active, dual i (v 4) = 0 ∧ dual i (selector i) = 1 ∧
        ∀ j ∈ active, j ≠ i → dual i (selector j) = 0 := by decide
    exact fun i hi => ⟨dual i, h i hi⟩
  decompose := by
    have h : ∀ x : V, ∃ T ∈ active.powerset,
        x = ∑ i ∈ T, selector i ∨ x = (∑ i ∈ T, selector i) + v 4 := by decide
    intro x
    obtain ⟨T, ht, hx⟩ := h x
    refine ⟨T, mem_powerset.mp ht, ?_⟩
    rcases hx with he | he
    · exact ⟨0, Or.inl rfl, by rw [add_zero]; exact he⟩
    · exact ⟨v 4, Or.inr rfl, he⟩

private theorem strategicTable : namedFrame.allow = strategic := by
  apply funext
  decide

private theorem frameTarget : namedFrame.goal = v 12 := by decide

theorem strategicSaturated : saturated strategic univ (v 12) := by
  rw [← strategicTable, ← frameTarget]
  exact namedFrame.saturation

theorem strategicSpan (T : Finset V) (hT : T.card ≤ 2) :
    v 12 ∈ space strategic (univ \ T) := by
  rw [← strategicTable, ← frameTarget]
  exact namedFrame.strategic T (by rw [dim]; exact hT)

end Tables

section Properties

theorem commonRows (hS : S = strategic ∨ S = universal) : special S univ = active := by
  have h : ∀ i : V, 1 < (S i).card ↔ i ∈ active := by rcases hS with rfl | rfl <;> decide
  ext i
  simp only [special, mem_filter, mem_univ, true_and, h]

theorem shadows (hS : S = strategic ∨ S = universal) : completePairs base S := by
  have hz := zero_allowed hS
  refine ⟨?_, ?_, ?_⟩
  · intro i y
    exact ⟨base i + y, by simpa [member, offset] using hz i⟩
  · intro i z
    exact ⟨z - base i, by simpa [member, offset] using hz i⟩
  · intro y z
    by_cases h : z - y = 0
    · refine ⟨v 4, ?_⟩
      rw [member, offset, h]
      rcases hS with rfl | rfl <;> decide
    · refine ⟨z - y, ?_⟩
      simpa [member, offset, base, h] using hz (z - y)

/-- No perfect matching, with a physical repair for every single insertion. -/
theorem saturatedPhysical (hS : S = strategic ∨ S = universal) : physicalSaturated base S := by
  apply (Displacement.actual_saturation rfl).mpr
  rw [base_target]
  rcases hS with rfl | rfl
  · exact strategicSaturated
  · exact universalSaturated

/-- A matching through each particular previously missing physical triple.
Its two bijections agree with the prescribed insertion on that row. -/
theorem namedRepair (hS : S = strategic ∨ S = universal) {i y z : V}
    (h : ¬ member base S i y z) :
    ∃ Y Z : V ≃ V, Y i = y ∧ Z i = z ∧ ∀ j, j ≠ i → member base S j (Y j) (Z j) :=
  repair_uses_insertion (saturatedPhysical hS) h

theorem strategicSize : (edges base strategic).card = 400 := by
  rw [edges_card, ← strategicTable, namedFrame.total, side, dim]

theorem universalSize : (edges base universal).card = 448 := by
  rw [edges_card, ← universalTable, basisRows_sum, side]
  decide

theorem missingCounts :
    (univ \ edges base strategic).card = 3696 ∧ (univ \ edges base universal).card = 3648 := by
  have h : Fintype.card (V × V × V) = 4096 := by
    rw [Fintype.card_prod, Fintype.card_prod V V, side]
  rw [card_univ_sdiff, card_univ_sdiff, h, strategicSize, universalSize]
  decide

theorem firstRejection (hS : S = strategic ∨ S = universal) : firstRejects base S 3 := by
  constructor
  · intro k hk
    apply accepts_of_neutral (Equiv.refl V) 0 unchanged (zero_allowed hS) k
      (by rw [side]; omega)
    · intro T ht
      rw [base_target]
      rcases hS with rfl | rfl
      · exact strategicSpan T (by omega)
      · rw [universalSpan T (by omega)]
        trivial
    · exact fun T ht => positive hS T (by omega)
  · have h := raw_rejection (a := base) (S := S) rfl (by rw [dim]; decide)
      (saturatedPhysical hS).1
    rw [dim] at h
    exact h

theorem universalEvery : everySigned base universal 2 :=
  signed_of_full (Equiv.refl V) 0 unchanged (zero_allowed (Or.inr rfl)) 2
    (by rw [side]; decide) universalSpan

theorem strategicNotEvery : ¬ everySigned base strategic 2 :=
  fun h => actualObstruction (h 2 le_rfl pins pins_card col (sym (v 2))
    (legalPins (Or.inl rfl) (Or.inl rfl)))

/-- The named supports themselves, on the common baseline, realize
the two extremal statements with first rejection at depth three. -/
theorem namedExtremizers :
    extremizer base strategic 4 400 ∧ accepts base strategic 2 ∧ ¬ everySigned base strategic 2 ∧
    extremizer base universal 4 448 ∧ accepts base universal 2 ∧ everySigned base universal 2 := by
  have hs := firstRejection (Or.inl rfl)
  have hu := firstRejection (Or.inr rfl)
  exact ⟨⟨saturatedPhysical (Or.inl rfl), strategicSize, shadows (Or.inl rfl), hs,
      positive (Or.inl rfl)⟩, hs.1 2 (by decide), strategicNotEvery,
    ⟨saturatedPhysical (Or.inr rfl), universalSize, shadows (Or.inr rfl), hu,
      positive (Or.inr rfl)⟩, hu.1 2 (by decide), universalEvery⟩

theorem namedMinima :
    IsLeast (strategicSpectrum V V 4) (edges base strategic).card ∧
    IsLeast (universalSpectrum V V 4) (edges base universal).card := by
  have h := theorem2_general (I := V) (V := V) (by decide : 2 ≤ 4) dim rfl
  rw [strategicSize, universalSize]
  exact ⟨h.strategicMin, h.universalMin⟩

end Properties

section Residues

/-- Glue the chosen images on the pins to a bijection of their complements. -/
private theorem extendPins {T : Finset V} {f : V → V} (hf : Set.InjOn f (T : Set V))
    (g : ↥(univ \ T) ≃ ↥(univ \ T.image f)) :
    ∃ e : V ≃ V, (∀ i ∈ T, e i = f i) ∧ ∀ i : ↥(univ \ T), e i = (g i : V) := by
  let a : V → V := fun i =>
    if h : i ∈ T then f i else g ⟨i, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩
  have inT (i : V) (hi : i ∈ T) : a i = f i := dite_eq_left hi
  have outT (i : V) (hi : i ∉ T) :
      a i = (g ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩ : V) := dite_eq_right hi
  have sep (i j : V) (hi : i ∈ T) (hj : j ∉ T) : a i ≠ a j := by
    rw [inT i hi, outT j hj]
    intro h
    exact (mem_sdiff.mp (g ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩).property).2
      (mem_image.mpr ⟨i, hi, h⟩)
  have inj : Function.Injective a := by
    intro i j he
    by_cases hi : i ∈ T
    · by_cases hj : j ∈ T
      · rw [inT i hi, inT j hj] at he
        exact hf hi hj he
      · exact (sep i j hi hj he).elim
    by_cases hj : j ∈ T
    · exact (sep j i hj hi he.symm).elim
    rw [outT i hi, outT j hj] at he
    exact congrArg Subtype.val (g.injective (Subtype.ext he))
  exact ⟨Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card a).mpr ⟨inj, rfl⟩),
    inT, fun i => outT i (mem_sdiff.mp i.property).2⟩

/-- An actual perfect matching on the remaining vertices would extend
to a perfect matching on the original support. This covers any legal pins. -/
theorem noResidualPerfect {T : Finset V} {y z : V → V}
    (hS : S = strategic ∨ S = universal) (hl : legal base S T y z) :
    ¬ ∃ (Y : ↥(univ \ T) ≃ ↥(univ \ T.image y)) (Z : ↥(univ \ T) ≃ ↥(univ \ T.image z)),
      ∀ i : ↥(univ \ T), member base S i (Y i) (Z i) := by
  rintro ⟨Y, Z, h⟩
  obtain ⟨e, he, he'⟩ := extendPins hl.1 Y
  obtain ⟨f, hf, hf'⟩ := extendPins hl.2.1 Z
  apply (saturatedPhysical hS).1
  refine ⟨e, f, ?_⟩
  intro i
  by_cases hi : i ∈ T
  · rw [he i hi, hf i hi]
    exact hl.2.2 i hi
  let j : ↥(univ \ T) := ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩
  change member base S j (e j) (f j)
  rw [he' j, hf' j]
  exact h j

end Residues

end Primrose.Scaling.Side16
