module

public import PhysicalTen
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! Small prescribed offsets can be realized by disjoint physical triples.
The necessary charge is then inherited by every such choice. -/
namespace Primrose.Ten
open Finset

variable {I V : Type} [DecidableEq I] [AddCommGroup V]
variable {a : I → V} {S : I → Finset V} {T : Finset I} {y z : I → V}

private lemma inject_update {A : Type} [DecidableEq A] {u : I → A} {i : I} {b : A}
    (hi : i ∉ T) (h : Set.InjOn u (T : Set I)) (hb : b ∉ T.image u) :
    Set.InjOn (Function.update u i b) ((insert i T : Finset I) : Set I) := by
  have h0 : ∀ j ∈ T, Function.update u i b j = u j :=
    fun j hj => Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj)) b u
  rw [coe_insert, Set.injOn_insert (show i ∉ (T : Set I) from hi)]
  constructor
  · intro j hj k hk he
    rw [h0 j hj, h0 k hk] at he
    exact h hj hk he
  · rw [Function.update_self]
    rintro ⟨j,hj,hje⟩
    rw [h0 j hj] at hje
    exact hb (mem_image.mpr ⟨j,hj,hje⟩)

variable [Fintype V]

/-- General group, actual column and symbol choices. Each previous triple
blocks at most two choices of the next column at the chosen displacement. -/
theorem realize_offsets (a f : I → V) (T : Finset I)
    (hsize : 2 * T.card ≤ Fintype.card V + 1) :
    ∃ y z : I → V, Set.InjOn y (T : Set I) ∧ Set.InjOn z (T : Set I) ∧
      ∀ j ∈ T, offset a j (y j) (z j) = f j := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_⟩ <;> simp
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi] at hsize
    obtain ⟨y,z,hy,hz,hoff⟩ := ih (by omega)
    let block : I → V := fun j => z j - (f i + a i)
    have hsmall : (T.image y ∪ T.image block).card < (univ : Finset V).card := by
      rw [card_univ]
      have h1 := card_union_le (T.image y) (T.image block)
      have h2 : (T.image y).card ≤ T.card := card_image_le
      have h3 : (T.image block).card ≤ T.card := card_image_le
      omega
    obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card hsmall
    have hb' : b ∉ T.image y := fun h => hb (mem_union_left _ h)
    have hc : f i + a i + b ∉ T.image z := by
      intro h
      obtain ⟨j,hj,he⟩ := mem_image.mp h
      apply hb
      exact mem_union_right _ (mem_image.mpr ⟨j,hj,by unfold block; rw [he]; abel⟩)
    refine ⟨_,_,inject_update hi hy hb',inject_update hi hz hc,?_⟩
    intro j hj
    rcases mem_insert.mp hj with he|hm
    · subst j
      rw [Function.update_self, Function.update_self]
      unfold offset
      abel
    · have ne : j ≠ i := fun he => hi (he ▸ hm)
      rw [Function.update_of_ne ne, Function.update_of_ne ne]
      exact hoff j hm

variable [Fintype I] [DecidableEq V]

theorem charge_all (k : ℕ) (hsize : 2 * k ≤ Fintype.card V + 1)
    (hh : ∀ q ≤ k, allSigned a S q) :
    ∀ T ⊆ (univ : Finset I), T.card ≤ k → ∀ f : I → V, (∀ j ∈ T, f j ∈ S j) →
      target a - (∑ j ∈ T, f j) ∈ generated S (univ \ T) := by
  intro T _ ht f hf
  obtain ⟨y,z,hy,hz,he⟩ := realize_offsets a f T (by omega)
  have hleg : legal a S T y z :=
    ⟨hy,hz,fun i hi => by rw [he i hi]; exact hf i hi⟩
  have signedP := hh _ ht T rfl y z hleg
  have h := signed_charge hleg signedP
  rw [sum_congr rfl he] at h
  exact h

variable [Module (ZMod 2) V]

omit [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] in
theorem generated_le_space (S : I → Finset V) (T : Finset I) :
    generated S T ≤ (space S T).toAddSubgroup :=
  (AddSubgroup.closure_le _).mpr (fun _ hx => Submodule.subset_span hx)

omit [Fintype I] [DecidableEq I] [DecidableEq V] in
/-- No bound on d is needed for the small-offset packing inequality. -/
theorem room (V : Type) [AddCommGroup V] [Fintype V] [Module (ZMod 2) V] :
    2 * (Module.finrank (ZMod 2) V - 2) ≤ Fintype.card V + 1 := by
  have bound : ∀ n : ℕ, 2 * n ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ]
      by_cases h : n = 0
      · subst n
        decide
      · omega
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have h := bound (Module.finrank (ZMod 2) V)
  omega

/-- Physical all-history premise translated to precisely the binary row test. -/
theorem binary_charge_all
    (hh : ∀ q ≤ Module.finrank (ZMod 2) V - 2, allSigned a S q) :
    ∀ T ⊆ (univ : Finset I), T.card ≤ Module.finrank (ZMod 2) V - 2 →
      ∀ f : I → V, (∀ j ∈ T, f j ∈ S j) →
        target a - (∑ j ∈ T, f j) ∈ space S (univ \ T) := by
  intro T hT hsize f hf
  exact generated_le_space S _ (charge_all _ (room V) hh T hT hsize f hf)

end Primrose.Ten
