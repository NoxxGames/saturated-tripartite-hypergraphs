module

public import SharpWeights

@[expose] public section

/-! The m = 4, u = 1 lower example in pure-edge-endpoints.tex.
Rows, columns and symbols are the four actual residues, starting at zero. -/
namespace Primrose.Sharp.Four
open Finset Ten

abbrev V := ZMod 4
def base (i : V) : V := if i = 0 then 2 else i
def neutral (_ : V) : Finset V := {0}
def offsets (i : V) : Finset V := if i = 1 then {0, 1} else {0}

def cut (i j k : V) : Prop :=
  (i = 1 ∧ j = 0 ∧ k = 1) ∨ (i = 3 ∧ j = 3 ∧ k = 2)

def live (i j k : V) : Prop := member base neutral i j k ∧ ¬ cut i j k
def added (i j k : V) : Prop := i = 1 ∧ k = j + 2
def support (i j k : V) : Prop := member base offsets i j k ∧ ¬ cut i j k

theorem near : ∃ (e : V ≃ V) (b : V), ∀ i, i ≠ b → base i = e i :=
  ⟨Equiv.refl _, 0, fun _ hi => ite_eq_right hi⟩

theorem contains_zero : ∀ i, 0 ∈ offsets i := by decide

theorem cut_neutral : ∀ i j k, cut i j k → member base neutral i j k := by
  unfold cut member
  decide

private theorem cut_unique {i j k a b c : V} (h : cut i j k) (h' : cut a b c)
    (same : i = a ∨ j = b ∨ k = c) : i = a ∧ j = b ∧ k = c := by
  revert same
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

theorem budget : Damage.budget cut 1 := by
  classical
  refine ⟨fun i => card_le_one.mpr ?_, fun j => card_le_one.mpr ?_, fun k => card_le_one.mpr ?_⟩
  · intro p hp q hq
    have h := cut_unique (mem_filter.mp hp).2 (mem_filter.mp hq).2 (Or.inl rfl)
    exact Prod.ext h.2.1 h.2.2
  · intro p hp q hq
    have h := cut_unique (mem_filter.mp hp).2 (mem_filter.mp hq).2 (Or.inr (Or.inl rfl))
    exact Prod.ext h.1 h.2.2
  · intro p hp q hq
    have h := cut_unique (mem_filter.mp hp).2 (mem_filter.mp hq).2 (Or.inr (Or.inr rfl))
    exact Prod.ext h.1 h.2.1

theorem not_zero_budget : ¬ Damage.budget cut 0 := by
  classical
  intro h
  have hn := h.1 1
  rw [Nat.le_zero, card_eq_zero] at hn
  exact (eq_empty_iff_forall_notMem.mp hn) (0, 1)
    (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨rfl, rfl, rfl⟩⟩)

theorem support_iff : ∀ i j k, support i j k ↔ live i j k ∨ added i j k := by
  unfold support live added member cut
  decide

theorem added_exact : ∀ i j k, added i j k ↔
    support i j k ∧ ¬live i j k ∧ offset base i j k = 1 := by
  unfold support live added member cut
  decide

local instance cutDecidable (i j k : V) : Decidable (cut i j k) := by
  unfold cut
  infer_instance

def survivors (S : V → Finset V) : Finset (V × V × V) :=
  (edges base S).filter fun p => ¬ cut p.1 p.2.1 p.2.2

theorem mem_survivors (S : V → Finset V) (i j k : V) :
    (i, j, k) ∈ survivors S ↔ member base S i j k ∧ ¬ cut i j k := by
  simp [survivors, edges, member, cut]

theorem fourteen : (survivors neutral).card = 14 := by decide
theorem eighteen : (survivors offsets).card = 18 := by decide
theorem four_new : (survivors offsets \ survivors neutral).card = 4 := by decide

def four {A : Type} (a b c d : A) (i : V) : A :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

/-- The six column orders from the manuscript's sideFourOrders macro. -/
def column : Fin 6 → V → V
  | 0 => four 0 2 3 1
  | 1 => four 0 3 1 2
  | 2 => four 1 3 0 2
  | 3 => four 2 1 3 0
  | 4 => four 3 1 2 0
  | 5 => four 3 2 0 1

def symbol (t : Fin 6) (i : V) : V := base i + column t i

theorem distinct : Function.Injective column := by
  have h : ∀ t s, column t 0 = column s 0 → column t 1 = column s 1 → t = s := by decide
  exact fun t s he => h t s (congrFun he 0) (congrFun he 1)

theorem table : ∀ t, (∀ i a, column t i = column t a → i = a) ∧
    (∀ i a, symbol t i = symbol t a → i = a) ∧
    ∀ i, live i (column t i) (symbol t i) := by
  unfold live member cut
  decide

theorem coverage : ∀ i j k, live i j k ↔
    ∃ t, column t i = j ∧ symbol t i = k := by
  unfold live member cut
  decide

noncomputable def colPerm (t : Fin 6) : V ≃ V :=
  Equiv.ofBijective (column t) (Finite.injective_iff_bijective.mp
    (fun i a => (table t).1 i a))

noncomputable def symPerm (t : Fin 6) : V ≃ V :=
  Equiv.ofBijective (symbol t) (Finite.injective_iff_bijective.mp
    (fun i a => (table t).2.1 i a))

theorem six_matchings (t : Fin 6) :
    legal base neutral univ (colPerm t) (symPerm t) ∧
    ∀ i, ¬ cut i (colPerm t i) (symPerm t i) :=
  ⟨⟨(colPerm t).injective.injOn, (symPerm t).injective.injOn,
    fun i _ => ((table t).2.2 i).1⟩, fun i => ((table t).2.2 i).2⟩

end Primrose.Sharp.Four
