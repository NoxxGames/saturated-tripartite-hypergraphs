module

public import QuartetRealize

@[expose] public section

namespace Primrose.Pruning.QuartetLift
open Finset Quartet Strategic

/-- Ordered offset choices equipped with an actual physical realization. -/
abbrev Completed (u v w : ℕ) :=
  (i : Fin 4) × (j : Fin 4) × (k : Fin 4) × (l : Fin 4) ×
    {p // realization (actual u v w i j k l) p}

/-- The exact same-mode filter already used to define Quartet.cells. -/
abbrev Selected (u v w : ℕ) (accept : Bool) :=
  (i : Fin 4) × (j : Fin 4) × (k : Fin 4) × (l : Fin 4) ×
    {p // same i j k l = accept ∧ realization (actual u v w i j k l) p}

lemma selected_fibre (u v w : ℕ) (t : Bool) (i j k l : Fin 4) :
    Nat.card {p // same i j k l = t ∧ realization (actual u v w i j k l) p} =
    if same i j k l = t then physical u v w i j k l else 0 := by
  by_cases ht : same i j k l = t
  · simp only [ht,true_and,ite_true,physical_realization]
  · simp [ht]

lemma selected_eq (u v w : ℕ) (t : Bool) :
    Nat.card (Selected u v w t) =
    ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      if same i j k l = t then physical u v w i j k l else 0 := by
  simp only [Selected,Nat.card_sigma,selected_fibre]

lemma partition (u v w : ℕ) :
    Nat.card (Completed u v w) =
      Nat.card (Selected u v w true) + Nat.card (Selected u v w false) := by
  rw [selected_eq,selected_eq]
  simp only [Completed,Nat.card_sigma,physical_realization,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  cases same i j k l <;> simp

def indicator (u v w s : ℕ) (t : Bool) (i j k l : Fin 4) : ℕ :=
  if classAt u v w i j k l == s && (same i j k l == t) then 1 else 0

lemma full_eq (f : ℕ → ℕ → ℕ → ℕ → ℕ) :
    full f = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, f i j k l := by
  have hf (h : ℕ → ℕ) : four h = ∑ i : Fin 4, h i := by rw [Fin.sum_univ_four]; rfl
  simp only [full,hf]

lemma cells_eq (u v w s : ℕ) (t : Bool) :
    cells u v w s t = ∑ i, ∑ j, ∑ k, ∑ l, indicator u v w s t i j k l := by
  rw [cells,full_eq]
  rfl

theorem first_weight (t : Bool) :
    Nat.card (Selected 6 9 47 t) = cells 6 9 47 0 t * 13839104 := by
  rw [selected_eq,cells_eq]
  simp only [sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  simp [first_per_word,indicator,independent,ite_mul]

theorem second_weight (t : Bool) :
    Nat.card (Selected 1 2 3 t) = cells 1 2 3 0 t * fourCount 64 0 +
      cells 1 2 3 1 t * fourCount 64 1 + cells 1 2 3 2 t * fourCount 64 2 := by
  simp only [selected_eq,cells_eq,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  have h := distinct_prefix i j k l
  rw [second_per_word]
  have hc : classAt 1 2 3 i j k l = 0 ∨ classAt 1 2 3 i j k l = 1 ∨
      classAt 1 2 3 i j k l = 2 := by omega
  rcases hc with e|e|e <;> simp [indicator,e,ite_mul]

theorem first_totals :
    Nat.card (Selected 6 9 47 true) = 442851328 ∧
    Nat.card (Completed 6 9 47) = 3542810624 := by
  rw [partition,first_weight,first_weight,first_cells.1,first_cells.2]
  decide

theorem second_totals :
    Nat.card (Selected 1 2 3 true) = 442854400 ∧
    Nat.card (Completed 1 2 3) = 3549948928 := by
  obtain ⟨p₀,f₀,p₁,f₁,p₂,f₂⟩ := second_cells
  rw [partition,second_weight,second_weight,p₀,f₀,p₁,f₁,p₂,f₂]
  obtain ⟨_,n₀,n₁,n₂,_⟩ := overlap_totals
  rw [n₀,n₁,n₂]
  decide

noncomputable def rate (u v w : ℕ) : ℚ :=
  Nat.card (Selected u v w true) / (Nat.card (Completed u v w) : ℚ)

theorem rates : rate 6 9 47 = 1/8 ∧ rate 1 2 3 = 432475/3466747 ∧ rate 1 2 3 ≠ 1/8 := by
  unfold rate
  rw [first_totals.1,first_totals.2,second_totals.1,second_totals.2]
  norm_num




end Primrose.Pruning.QuartetLift
