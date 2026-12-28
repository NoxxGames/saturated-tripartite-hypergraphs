module

public import ScalingExamplesCore

@[expose] public section

/-!
# Section 7. The three labelled nonbinary examples

The product coordinates are in manuscript order. All counts use the
actual physical edge set with one copy of each column and symbol.
-/

namespace Primrose.Scaling.Examples
open Finset Ten ProductRows

namespace Side243

def q : Fin 3 → ℕ := ![3, 9, 9]
instance nz (j : Fin 3) : NeZero (q j) := ⟨by fin_cases j <;> decide⟩
abbrev G := Grid q

/-- The three displayed entries are reduced modulo 3, 9 and 9. -/
def v (x y z : ℕ) : G := fun j => ((![x, y, z] j : ℕ) : ZMod (q j))

def roots : Finset G := {0, v 2 0 0}
def row (j : Fin 3) : G := v 0 0 (j.val + 1)
def base : G → G := Construction.change (missing q)
def S : G → Finset G := lists q roots row

theorem side : Fintype.card G = 243 := by
  rw [grid_card, Fin.prod_univ_three]
  rfl

theorem baseline :
    base 0 = v 1 1 1 ∧ (∀ i, i ≠ 0 → base i = i) ∧ target base = v 2 8 8 := by
  refine ⟨(change_zero q (by decide)).trans (by decide),
    fun _ hi => Construction.outside _ hi, (Construction.target_change _).trans (by decide)⟩

theorem row_inj : Function.Injective row := by
  have h : ∀ j k, row j = row k → j = k := by decide
  exact fun _ _ => h _ _

theorem sep : ∀ j, row j ∉ roots := by decide

def layout : Layout G (Fin 3) q 1 S :=
  placed (by decide) (by decide) (by decide) row_inj sep

theorem table :
    S 0 = axes q ∧ S (v 2 0 0) = axes q ∧
    S (v 0 0 1) = segment q 0 1 ∧ S (v 0 0 2) = segment q 1 7 ∧
    S (v 0 0 3) = segment q 2 7 := by
  have hs (j) : S (row j) = segment q j (q j - 2) := list_segment row_inj j (sep j)
  exact ⟨list_root row (by decide : (0 : G) ∈ roots),
    list_root row (by decide : v 2 0 0 ∈ roots), hs 0, hs 1, hs 2⟩

theorem otherRows (i : G) (hi : i ∉ ({0, v 2 0 0, v 0 0 1, v 0 0 2, v 0 0 3} : Finset G)) :
    S i = {0} := by
  apply list_rest
  · exact fun h => hi ((show roots ⊆ {0, v 2 0 0, v 0 0 1, v 0 0 2, v 0 0 3} by decide) h)
  · intro j hj
    exact hi (hj.symm ▸ (show ∀ k, row k ∈ ({0, v 2 0 0, v 0 0 1, v 0 0 2, v 0 0 3} :
      Finset G) by decide) j)

theorem listSizes :
    (S 0).card = 19 ∧ (S (v 2 0 0)).card = 19 ∧
    (S (v 0 0 1)).card = 2 ∧ (S (v 0 0 2)).card = 8 ∧ (S (v 0 0 3)).card = 8 := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := table
  rw [h₀, h₁, h₂, h₃, h₄, axes_size, Fin.sum_univ_three]
  exact ⟨rfl, rfl, seg_size _ _ (by decide), seg_size _ _ (by decide), seg_size _ _ (by decide)⟩

theorem total : (∑ i, (S i).card) = 294 := by
  rw [layout.count, side, Fintype.card_fin, Fin.sum_univ_three]
  rfl

theorem survives (T : Finset G) (hT : T.card ≤ 2) : generated S (univ \ T) = ⊤ :=
  layout.generated_full T hT

theorem rejects : ¬ canA S 3 univ (v 2 8 8) := by
  rw [show v 2 8 8 = missing q by decide]
  exact layout.rejection

theorem resistant : Resistant base S 2 :=
  product_transfer layout 0 (by change -axis q 0 1 ∈ roots; decide) rfl (by rw [side]; decide)

/-- The checked statement counts classes and physical triples separately.
Its repairs field realizes all 243 columns from the same class witness. -/
theorem checked : Checked base S 243 2 71442 58755 14277465 :=
  checkCounts side layout.zero resistant (by decide) total

theorem saving : (edges base S).card + 5346 = 243 * (243 + (2*23 + 2*10 + 13 - 6)) := by
  rw [checked.edgeCount, Primrose.Scaling.smallBoundary.2.2.2]

end Side243

namespace Side81

def q : Fin 4 → ℕ := fun _ => 3
instance nz (j : Fin 4) : NeZero (q j) := ⟨by change 3 ≠ 0; decide⟩
abbrev G := Grid q

def v (a b c d : ZMod 3) : G := ![a, b, c, d]

/-- Lexicographic index, with the final ternary entry changing first. -/
def index (x : G) : ℕ := 27 * (x 0).val + 9 * (x 1).val + 3 * (x 2).val + (x 3).val

def roots : Finset G := {v 2 0 0 0, 0, v 0 0 0 1}
def row : Fin 4 → G := ![v 0 0 0 2, v 0 0 1 0, v 0 0 1 1, v 0 0 1 2]
def base : G → G := Construction.change (missing q)
def S : G → Finset G := lists q roots row

theorem side : Fintype.card G = 81 := by
  rw [grid_card, Fin.prod_univ_four]
  rfl

theorem baseline :
    base 0 = v 1 1 1 1 ∧ index (base 0) = 40 ∧
    (∀ i, i ≠ 0 → base i = i) ∧ target base = v 2 2 2 2 := by
  have h : base 0 = v 1 1 1 1 := (change_zero q (by decide)).trans (by decide)
  exact ⟨h, by rw [h]; decide, fun _ hi => Construction.outside _ hi,
    (Construction.target_change _).trans (by decide)⟩

theorem index_injective : Function.Injective index := by
  intro x y h
  have hx (j : Fin 4) : (x j).val < 3 := (x j).val_lt
  have hy (j : Fin 4) : (y j).val < 3 := (y j).val_lt
  unfold index at h
  have h1 := hx 0
  have h2 := hx 1
  have h3 := hx 2
  have h4 := hx 3
  have h5 := hy 0
  have h6 := hy 1
  have h7 := hy 2
  have h8 := hy 3
  funext j
  apply ZMod.val_injective
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

theorem positions :
    roots.image index = {54, 0, 1} ∧ ∀ j : Fin 4, index (row j) = j.val + 2 := by decide

theorem row_inj : Function.Injective row := by
  intro i j h
  have he := congrArg index h
  rw [positions.2, positions.2] at he
  exact Fin.ext (by omega)

theorem sep : ∀ j, row j ∉ roots := by decide

def layout : Layout G (Fin 4) q 1 S :=
  placed (by decide) (by decide) (by decide) row_inj sep

theorem table :
    (∀ i ∈ roots, S i = axes q) ∧ (∀ j, S (row j) = segment q j 1) ∧
    (∀ i, i ∉ roots → (∀ j, i ≠ row j) → S i = {0}) :=
  ⟨fun _ hi => list_root row hi, fun j => list_segment row_inj j (sep j),
    fun _ hi h => list_rest hi h⟩

theorem listSizes :
    (∀ i ∈ roots, (S i).card = 9) ∧ (∀ j, (S (row j)).card = 2) := by
  constructor
  · intro i hi
    rw [table.1 i hi, axes_size, Fin.sum_univ_four]
    rfl
  · intro j
    rw [table.2.1 j]
    exact seg_size _ _ (by change 1 < 3; decide)

theorem total : (∑ i, (S i).card) = 109 := by
  rw [layout.count, side, Fintype.card_fin, Fin.sum_univ_four]
  rfl

theorem resistant : Resistant base S 3 :=
  product_transfer layout 0 (by change -axis q 0 1 ∈ roots; decide) rfl (by rw [side]; decide)

theorem checked : Checked base S 81 3 8829 6452 522612 :=
  checkCounts side layout.zero resistant (by decide) total

end Side81

namespace Side40
open Cyclic

abbrev G := ZMod 40
def base : G → G := Construction.change (-1)

private theorem fit : Fits 40 7 5 := ⟨by decide, by decide, by decide⟩
private def profile : Profile 40 5 := rectangle fit (by decide)

def widths (i : G) : ℕ := (if i = 0 then 3 else 0) + (if i = 1 then 2 else 0)

def S (i : G) : Finset G :=
  if i = 39 then finalRow (-1) (box 40 7 5)
  else if i = 2 then high 40 7 5
  else low 40 (widths i)

def active : Finset G := {0, 1, 2, 39}

private theorem sum_labels : (∑ x : G, x) = 20 := by
  have h (i : Fin 40) : ZMod.finEquiv 40 i = (i.val : G) := by
    rw [← ZMod.natCast_zmod_val (ZMod.finEquiv 40 i)]
    rfl
  rw [← Equiv.sum_comp (ZMod.finEquiv 40).toEquiv (fun x => x)]
  change ∑ i, ZMod.finEquiv 40 i = (20 : G)
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun x => (x : G)), ← Nat.cast_sum, sum_range_id]
  decide

theorem baseline :
    base 0 = 21 ∧ (∀ i, i ≠ 0 → base i = i) ∧ target base = 39 := by
  refine ⟨?_, fun _ hi => Construction.outside _ hi, (Construction.target_change _).trans (by decide)⟩
  rw [base, Construction.change, Function.update_self, sum_labels]
  decide

theorem table : S 0 = low 40 3 ∧ S 1 = low 40 2 ∧ S 2 = high 40 7 5 ∧
    S 39 = finalRow (-1) (box 40 7 5) := by
  refine ⟨?_, ?_, ?_, ite_eq_left rfl⟩
  · rw [S, ite_eq_right (by decide), ite_eq_right (by decide), show widths 0 = 3 by decide]
  · rw [S, ite_eq_right (by decide), ite_eq_right (by decide), show widths 1 = 2 by decide]
  · rw [S, ite_eq_right (by decide), ite_eq_left rfl]

theorem otherRows {i : G} (hi : i ∉ active) : S i = {0} := by
  simp only [active, mem_insert, mem_singleton, not_or] at hi
  rw [S, ite_eq_right hi.2.2.2, ite_eq_right hi.2.2.1]
  have h : widths i = 0 := by simp [widths, hi.1, hi.2.1]
  rw [h]
  ext x
  simp [in_low]

theorem listSizes :
    (S 0).card = 4 ∧ (S 1).card = 3 ∧ (S 2).card = 4 ∧ (S 39).card = 16 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := table
  rw [h₀, h₁, h₂, h₃, low_size (by decide), low_size (by decide), fit.card_high,
    final_size, fit.card_box, ZMod.card]
  decide

private theorem sat : saturated S univ (-1) := by
  apply profile.saturated_rows (R := S) (W := widths) (mem_univ (39 : G))
    (mem_erase.mpr ⟨show (2 : G) ≠ 39 by decide, mem_univ _⟩) table.2.2.1 _ _ table.2.2.2
  · intro i hi
    rw [S, ite_eq_right (mem_erase.mp (mem_of_mem_erase hi)).1, ite_eq_right (mem_erase.mp hi).1]
  · have h₀ : (0 : G) ∈ (univ.erase (39 : G)).erase 2 := by
      simp [show (0 : G) ≠ 2 by decide, show (0 : G) ≠ 39 by decide]
    have h₁ : (1 : G) ∈ (univ.erase (39 : G)).erase 2 := by
      simp [show (1 : G) ≠ 2 by decide, show (1 : G) ≠ 39 by decide]
    unfold widths
    rw [sum_add_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left h₀, ite_eq_left h₁]

theorem active_eq : special S univ = active := by
  ext i
  simp only [special, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    by_contra hn
    rw [otherRows hn, card_singleton] at h
    exact (lt_irrefl 1) h
  · intro h
    obtain ⟨h₀, h₁, h₂, h₃⟩ := listSizes
    simp only [active, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> omega

theorem good : Good 40 3 S := by
  have hlast : S (-1) = finalRow (-1) profile.S := by
    rw [show (-1 : G) = 39 by decide]
    exact table.2.2.2
  refine ⟨?_, sat, by rw [hlast]; exact profile.last_gen (by decide), ?_, ?_⟩
  · intro i
    unfold S
    split
    · exact profile.last_zero (by decide)
    split
    · exact profile.zero
    · exact low_zero _ _
  · rw [active_eq]
    decide
  · intro i hi
    rw [active_eq] at hi
    simp only [active, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · rw [table.1]
      exact gen_one (one_low (by decide) (by decide))
    · rw [table.2.1]
      exact gen_one (one_low (by decide) (by decide))
    · rw [table.2.2.1]
      exact profile.gen
    · rw [table.2.2.2]
      exact gen_one (profile.last_gen (by decide))

theorem total : (∑ i, (S i).card) = 63 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := listSizes
  have ha : (∑ i ∈ active, (S i).card) = 27 := by
    rw [active, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide),
      h₀, h₁, h₂, h₃]
    rfl
  have hb : (∑ i ∈ univ \ active, (S i).card) = 36 := by
    rw [sum_const_nat (m := 1) (fun i hi => by rw [otherRows (mem_sdiff.mp hi).2, card_singleton]),
      card_univ_sdiff, ZMod.card, show active.card = 4 by decide]
  rw [← sum_sdiff (subset_univ active), ha, hb]

theorem resistant : Resistant base S 3 := by
  obtain ⟨hz, hs, h1, hct, hgen⟩ := good
  refine transfer_special (a := base) (Equiv.refl _) 0 (fun _ hi => Construction.outside _ hi)
    hz ?_ (Construction.complete _ hz (one_not_zero (by decide)) h1)
    (by rw [ZMod.card]; decide) hct hgen
  rw [base, Construction.target_change]
  exact hs

theorem checked : Checked base S 40 3 2520 1537 61480 :=
  checkCounts (ZMod.card _) good.1 resistant (by decide) total

end Side40

end Primrose.Scaling.Examples
