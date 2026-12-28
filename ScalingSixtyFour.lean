module

public import Theorem2

@[expose] public section

/-! Section 7, the two named side-64 tables. Coordinates start at the low bit. -/
namespace Primrose.Scaling.Side64
open Finset Ten Module

abbrev F := ZMod 2
abbrev V := Fin 6 → F

def v (n : ℕ) : V := fun i => ((n / 2^i.val : ℕ) : F)

def A : Finset V := {v 16, 0, v 1, v 2, v 3}
def B : Finset V := {v 32, 0, v 1, v 2, v 3}
def units : Finset V := {v 1, v 2, v 4, v 8, v 16, v 32}

/-- The final pair {15,47} is read in reverse order in the frame,
so that the five frame vectors sum to 32. -/
def g (i : V) : V :=
  if i = v 16 then v 1 else if i = 0 then v 2 else if i = v 1 then v 4
  else if i = v 2 then v 8 else v 47

def bit (i : Fin 6) : V →ₗ[F] F := LinearMap.proj i
def dual (i : V) : V →ₗ[F] F :=
  if i = v 16 then bit 0 + bit 5 else if i = 0 then bit 1 + bit 5
  else if i = v 1 then bit 2 + bit 5 else if i = v 2 then bit 3 + bit 5 else bit 5

theorem side : Fintype.card V = 64 := by simp [V, F, ZMod.card]
theorem dim : finrank F V = 6 := by simp [V, F]

theorem labels : Function.Bijective (fun n : Fin 64 => v n.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_fin, side]⟩
  intro n m h
  have eq (j : Fin 6) : n.val / 2^j.val % 2 = m.val / 2^j.val % 2 := by
    have hh := congrArg ZMod.val (congrFun h j)
    simpa only [v, ZMod.val_natCast] using hh
  have h0 : n.val / 1 % 2 = m.val / 1 % 2 := eq 0
  have h1 : n.val / 2 % 2 = m.val / 2 % 2 := eq 1
  have h2 : n.val / 4 % 2 = m.val / 4 % 2 := eq 2
  have h3 : n.val / 8 % 2 = m.val / 8 % 2 := eq 3
  have h4 : n.val / 16 % 2 = m.val / 16 % 2 := eq 4
  have h5 : n.val / 32 % 2 = m.val / 32 % 2 := eq 5
  exact Fin.ext (by omega)

theorem unit_basis : switches (Pi.basisFun F (Fin 6)) = units := by
  unfold switches
  have eq : ⇑(Pi.basisFun F (Fin 6)) = (fun j => Pi.single j 1) := funext (Pi.basisFun_apply _ _)
  rw [eq]
  decide

private theorem span_frame : lin (insert (v 16) (A.image g)) = ⊤ := by
  let D := insert (v 16) (A.image g)
  have h32 : v 32 ∈ lin D := by
    have hs : (∑ i ∈ A, g i) = v 32 := by decide
    rw [← hs]
    exact (lin D).sum_mem fun i hi =>
      Submodule.subset_span (mem_insert_of_mem (mem_image_of_mem g hi))
  apply top_unique
  rw [← switches_span (Pi.basisFun F (Fin 6)), unit_basis]
  apply Submodule.span_le.mpr
  intro x hx
  by_cases he : x = v 32
  · exact he.symm ▸ h32
  have sub : units.erase (v 32) ⊆ D := by
    unfold D
    decide
  exact Submodule.subset_span (sub (mem_erase.mpr ⟨he, hx⟩))

theorem decompose (x : V) :
    ∃ T ⊆ A, ∃ y : V, (y = 0 ∨ y = v 16) ∧ x = (∑ i ∈ T, g i) + y := by
  obtain ⟨D, hD, hsum⟩ := binary_subset_sum (S := insert (v 16) (A.image g)) (x := x)
    (by rw [span_frame]; trivial)
  let T := A.filter (fun i => g i ∈ D.erase (v 16))
  have ht : T ⊆ A := filter_subset _ _
  have hi : Set.InjOn g (A : Set V) := card_image_iff.mp (by decide)
  have im : T.image g = D.erase (v 16) := by
    ext u
    constructor
    · intro h
      obtain ⟨i, hit, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hit).2
    · intro h
      have hmem := (mem_insert.mp (hD (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
      obtain ⟨i, hai, rfl⟩ := mem_image.mp hmem
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hai, h⟩, rfl⟩
  have he : (∑ u ∈ D.erase (v 16), u) = ∑ i ∈ T, g i := by
    rw [← im, sum_image (hi.mono (show (T : Set V) ⊆ A from ht))]
  by_cases h : v 16 ∈ D
  · exact ⟨T, ht, v 16, Or.inr rfl, by rw [← he, sum_erase_add _ _ h, hsum]⟩
  · exact ⟨T, ht, 0, Or.inl rfl, by rw [← he, erase_eq_of_notMem h, hsum, add_zero]⟩

def frame : Strategic.Frame V V where
  rows := A
  a := v 16
  g := g
  count := by rw [dim]; decide
  many := by decide
  height := ⟨bit 4, by decide, by decide⟩
  test := by
    have h : ∀ i ∈ A, dual i (v 16) = 0 ∧ dual i (g i) = 1 ∧
        ∀ j ∈ A, j ≠ i → dual i (g j) = 0 := by decide
    exact fun i hi => ⟨dual i, h i hi⟩
  decompose := decompose

def selector (i : V) : V :=
  if i = v 16 then v 1 else if i = 0 then v 2 else if i = v 1 then v 4
  else if i = v 2 then v 8 else v 15

def strategic (i : V) : Finset V :=
  if i ∈ A then {0, v 16, selector i, selector i + v 32} else {0}

def universal (i : V) : Finset V := if i ∈ B then insert 0 units else {0}

theorem strategic_table : frame.allow = strategic := by
  have h : ∀ i ∈ A, frame.allow i = strategic i := by decide
  funext i
  by_cases hi : i ∈ A
  · exact h i hi
  · rw [Strategic.Frame.allow, ite_eq_right (show i ∉ frame.rows from hi), strategic, ite_eq_right hi]

theorem universal_table : basisRows B (switches (Pi.basisFun F (Fin 6))) = universal := by
  rw [unit_basis]
  rfl

theorem strategic_goal : frame.goal = v 48 := by decide

theorem universal_goal : (∑ u ∈ switches (Pi.basisFun F (Fin 6)), u) = v 63 := by
  rw [unit_basis]
  decide

/-- The five printed strategic rows in order, including the last
selector 15. All other rows have the neutral singleton. -/
theorem strategicRows :
    strategic (v 16) = {0, v 16, v 1, v 33} ∧
    strategic 0 = {0, v 16, v 2, v 34} ∧
    strategic (v 1) = {0, v 16, v 4, v 36} ∧
    strategic (v 2) = {0, v 16, v 8, v 40} ∧
    strategic (v 3) = {0, v 16, v 15, v 47} ∧
    ∀ i ∉ A, strategic i = {0} := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact fun _ hi => ite_eq_right hi

theorem universalRows :
    (∀ i ∈ B, universal i = {0, v 1, v 2, v 4, v 8, v 16, v 32}) ∧
    (∀ i ∉ B, universal i = {0}) :=
  ⟨fun _ hi => ite_eq_left hi, fun _ hi => ite_eq_right hi⟩

def base (L i : V) : V := if i = 0 then L else i
abbrev strategicBase : V → V := base (v 48)
abbrev universalBase : V → V := base (v 63)

theorem unchanged (L i : V) (h : i ≠ 0) : base L i = Equiv.refl V i := ite_eq_right h

theorem target_base (L : V) : target (base L) = L := by
  have sum0 : (∑ i : V, i) = 0 := Placement.sum_vectors (by rw [dim]; decide)
  have h (i : V) : base L i = i + (if i = 0 then L else 0) := by
    by_cases hi : i = 0 <;> simp [hi, base]
  unfold target
  simp_rw [h]
  rw [sum_add_distrib, sum0, zero_add, ZModModule.neg_eq_self]
  simp

theorem baselines :
    strategicBase 0 = v 48 ∧ universalBase 0 = v 63 ∧
    (∀ i ≠ 0, strategicBase i = i ∧ universalBase i = i) ∧
    target strategicBase = v 48 ∧ target universalBase = v 63 :=
  ⟨ite_eq_left rfl, ite_eq_left rfl,
    fun i hi => ⟨unchanged _ i hi, unchanged _ i hi⟩, target_base _, target_base _⟩

theorem strategicSpan (T : Finset V) (ht : T.card ≤ 4) :
    v 48 ∈ space strategic (univ \ T) := by
  rw [← strategic_table, ← strategic_goal]
  exact frame.strategic T (by rw [dim]; exact ht)

theorem universalSpan (T : Finset V) (ht : T.card ≤ 4) :
    space universal (univ \ T) = ⊤ := by
  rw [← universal_table]
  exact basisRows_residual B (Pi.basisFun F (Fin 6)) (by decide) T ht (by decide)

theorem strategicZero (i : V) : 0 ∈ strategic i := by
  rw [← strategic_table]
  exact frame.zero_allow i

theorem universalZero (i : V) : 0 ∈ universal i := by
  rw [← universal_table]
  exact basisRows_zero _ _ i

theorem strategicSize : (edges strategicBase strategic).card = 5056 := by
  rw [edges_card, ← strategic_table, frame.total, dim, side]

theorem universalSize : (edges universalBase universal).card = 6016 := by
  rw [edges_card, ← universal_table, basisRows_sum, side]
  decide

private theorem liftNamed {S : V → Finset V} {L u : V} {N : ℕ}
    (hz : ∀ i, 0 ∈ S i) (sat : saturated S univ L)
    (hn : u ≠ 0) (hu : u ∈ S u)
    (stable : ∀ T : Finset V, T.card ≤ 4 → L ∈ space S (univ \ T))
    (hN : (edges (base L) S).card = N) :
    extremizer (base L) S 6 N := by
  have ps : physicalSaturated (base L) S :=
    (Displacement.actual_saturation rfl).mpr (by rwa [target_base])
  have pos := positive_through_replacement (Equiv.refl V) 0 (unchanged L) hz 4
    (by rw [side]; decide)
  have shadows : completePairs (base L) S := by
    refine ⟨?_, ?_, ?_⟩
    · intro i y
      exact ⟨base L i + y, by simpa [member, offset] using hz i⟩
    · intro i z
      exact ⟨z - base L i, by simpa [member, offset] using hz i⟩
    · intro y z
      by_cases h : z - y = 0
      · refine ⟨u, ?_⟩
        rw [member, offset, h, zero_sub, ZModModule.neg_eq_self, unchanged _ _ hn]
        exact hu
      · exact ⟨z - y, by simpa [member, offset, base, h] using hz (z - y)⟩
  refine ⟨ps, hN, shadows, ⟨?_, ?_⟩, pos⟩
  · intro k hk
    refine accepts_of_neutral (Equiv.refl V) 0 (unchanged L) hz k (by rw [side]; omega) ?_ ?_
    · intro T ht
      rw [target_base]
      exact stable T (by omega)
    · exact fun T ht => pos T (by omega)
  · have h := raw_rejection (a := base L) (S := S) rfl (by rw [dim]; decide) ps.1
    rw [dim] at h
    exact h

theorem strategicChecked : extremizer strategicBase strategic 6 5056 := by
  apply liftNamed strategicZero _ (by decide : v 16 ≠ 0) (by decide) strategicSpan strategicSize
  rw [← strategic_table, ← strategic_goal]
  exact frame.saturation

theorem universalChecked : extremizer universalBase universal 6 6016 := by
  refine liftNamed universalZero ?_ (by decide : v 32 ≠ 0) (by decide) ?_ universalSize
  · rw [← universal_table, ← universal_goal]
    exact basisRows_saturated B (Pi.basisFun F (Fin 6)) (by decide) (by decide)
  · intro T ht
    rw [universalSpan T ht]
    trivial

theorem universalEvery : everySigned universalBase universal 4 :=
  signed_of_full (Equiv.refl V) 0 (unchanged _) universalZero 4
    (by rw [side]; decide) universalSpan

theorem namedMinima :
    IsLeast (strategicSpectrum V V 6) (edges strategicBase strategic).card ∧
    IsLeast (universalSpectrum V V 6) (edges universalBase universal).card := by
  have h := theorem2_general (I := V) (V := V) (by decide : 2 ≤ 6) dim rfl
  rw [strategicSize, universalSize]
  exact ⟨h.strategicMin, h.universalMin⟩

theorem strategicNotEvery : ¬ everySigned strategicBase strategic 4 := by
  intro h
  have hmin := namedMinima.2.2 (show (edges strategicBase strategic).card ∈ universalSpectrum V V 6
    from ⟨strategicBase, strategic, strategicChecked.1, h, rfl⟩)
  rw [strategicSize, universalSize] at hmin
  omega

theorem missingCounts :
    (univ \ edges strategicBase strategic).card = 257088 ∧
    (univ \ edges universalBase universal).card = 256128 := by
  have hc : Fintype.card (V × V × V) = 262144 := by
    rw [Fintype.card_prod, Fintype.card_prod V V, side]
  rw [card_univ_sdiff, card_univ_sdiff, hc, strategicSize, universalSize]
  decide

theorem tests :
    accepts strategicBase strategic 4 ∧ ¬ accepts strategicBase strategic 5 ∧
    accepts universalBase universal 4 ∧ ¬ accepts universalBase universal 5 ∧
    ¬ everySigned strategicBase strategic 4 ∧ everySigned universalBase universal 4 := by
  have hs := strategicChecked.2.2.2.1
  have hu := universalChecked.2.2.2.1
  exact ⟨hs.1 _ (by decide), hs.2, hu.1 _ (by decide), hu.2, strategicNotEvery, universalEvery⟩

/-- The only rows with more than the neutral choice are the printed five. -/
theorem activeRows :
    special strategic univ = A ∧ special universal univ = B := by
  constructor
  · ext i
    simp only [special, mem_filter, mem_univ, true_and]
    by_cases hi : i ∈ A
    · rw [← strategic_table, frame.size (show i ∈ frame.rows from hi)]
      exact iff_of_true (by decide) hi
    · simp [strategic, hi]
  · ext i
    simp only [special, mem_filter, mem_univ, true_and]
    by_cases hi : i ∈ B
    · rw [universal, ite_eq_left hi]
      exact iff_of_true (by decide) hi
    · simp [universal, hi]

/-- The repair uses the particular missing physical triple, for every
choice of column, and all other selected edges are in the original chart. -/
def Repairs (a : V → V) (S : V → Finset V) : Prop :=
  ∀ i b c, ¬ member a S i b c → ∃ Y Z : V ≃ V,
    Y i = b ∧ Z i = c ∧ ∀ j, j ≠ i → member a S j (Y j) (Z j)

theorem repairs : Repairs strategicBase strategic ∧ Repairs universalBase universal :=
  ⟨fun _ _ _ h => repair_uses_insertion strategicChecked.1 h,
   fun _ _ _ h => repair_uses_insertion universalChecked.1 h⟩

/-- The side-64 rows of the examples table, in the original binary model. -/
theorem namedSide64 :
    extremizer strategicBase strategic 6 5056 ∧
    (univ \ edges strategicBase strategic).card = 257088 ∧
    accepts strategicBase strategic 4 ∧ ¬ everySigned strategicBase strategic 4 ∧
    extremizer universalBase universal 6 6016 ∧
    (univ \ edges universalBase universal).card = 256128 ∧
    accepts universalBase universal 4 ∧ everySigned universalBase universal 4 :=
  ⟨strategicChecked, missingCounts.1, tests.1, strategicNotEvery, universalChecked,
    missingCounts.2, tests.2.2.1, universalEvery⟩

end Primrose.Scaling.Side64
