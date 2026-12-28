module

public import UniformHistory

@[expose] public section

/-!
# Independent offset sampling and physical reweighting

The ratio concerns the tuple sample space only. A separate equivalence
transports physical realizations along an affine relabelling of the
displacements and does not assert constancy for arbitrary placements.
-/

namespace Primrose.Strategic
open Finset Module Ten

namespace Frame
variable {I V : Type} [DecidableEq I] [Fintype I] [AddCommGroup V] [Module (ZMod 2) V]
    [DecidableEq V] (F : Frame I V)

lemma special_eq : special F.allow univ = F.rows := by
  ext i
  rw [special,mem_filter]
  by_cases h : i ∈ F.rows
  · simp [h,F.size h]
  · simp [allow,h]

/-- The pass probability when each original allowed value is
sampled uniformly, independently at the fixed physical rows. -/
theorem rate {T : Finset I} (ht : T.card ≤ finrank (ZMod 2) V - 2)
    (hp : (T ∩ F.rows).Nonempty) :
    (F.good T).card / ((tuples T F.allow).card : ℚ) =
        1 / (2 : ℚ)^((T ∩ F.rows).card - 1) := by
  have h : T.card < F.rows.card := by have := F.count;have := F.many;omega
  obtain ⟨all,_⟩ := F.counts h hp
  have ne : (tuples T F.allow).card ≠ 0 := by rw [all]; exact (Nat.pow_pos (by decide)).ne'
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr ne) (pow_ne_zero _ (by decide)),one_mul]
  exact_mod_cast F.fraction h hp

theorem rate_four {T : Finset I} (ht : T.card ≤ finrank (ZMod 2) V - 2)
    (hp : (T ∩ F.rows).card = 4) :
    (tuples T F.allow).card = 256 ∧ (F.good T).card = 32 ∧
    (F.good T).card / ((tuples T F.allow).card : ℚ) = 1/8 := by
  have h : T.card < F.rows.card := by have := F.count; have := F.many; omega
  have hn : (T ∩ F.rows).Nonempty := card_pos.mp (by omega)
  have q := F.counts h hn
  have r := F.rate ht hn
  rw [hp] at q r
  exact ⟨q.1,q.2, r.trans (by norm_num)⟩

/-- Formal statement combining the signed fraction and actual realizability
on any labelled physical placement of the strategic family. -/
theorem uniform_history [Fintype V] {a : I → V}
    (e : I ≃ V) (b : I) (ha : ∀ i,i ≠ b → a i=e i) (hL : Ten.target a = F.goal)
    (T : Finset I) (ht : T.card ≤ finrank (ZMod 2) V - 2) (hp : (T ∩ F.rows).Nonempty) :
    (tuples T F.allow).card = 4^(T ∩ F.rows).card ∧
    (F.good T).card = 2*2^(T ∩ F.rows).card ∧
    (F.good T).card / ((tuples T F.allow).card : ℚ) = 1/(2:ℚ)^((T ∩ F.rows).card - 1) ∧
    ∀ f ∈ tuples T F.allow,
      (∃ y z, Ten.legal a F.allow T y z ∧ ∀ i ∈ T, offset a i (y i) (z i) = f i) ∧
      ∀ y z, Ten.legal a F.allow T y z → (∀ i ∈ T, offset a i (y i) (z i) = f i) →
        (Ten.signed a F.allow T y z ↔ f ∈ F.good T) ∧
        (Ten.signed a F.allow T y z ↔ F.sameMode T f) := by
  have h : T.card < F.rows.card := by have := F.count;have := F.many;omega
  obtain ⟨all,g⟩ := F.counts h hp
  refine ⟨all,g,F.rate ht hp,?_⟩
  intro f hf
  obtain ⟨some,signed_eq⟩ := F.physical e b ha hL h f hf
  refine ⟨some,?_⟩
  intro y z hl hseq
  have hiff := signed_eq y z hl hseq
  exact ⟨hiff.trans ((F.uniform_iff h (((in_tuples ..).mp hf).1)).symm.trans
    (by rw [F.in_good];simp only [hf,true_and])),hiff⟩

end Frame

section Transport

variable {J V : Type} [AddCommGroup V]

/-- Rows are already fixed. A physical realization is a column and symbol
assignment with the prescribed displacement in each row. -/
def realization (r : J → V) (p : (J → V) × (J → V)) : Prop :=
  Function.Injective p.1 ∧ Function.Injective p.2 ∧
    ∀ i, p.2 i - p.1 i = r i

/-- Whenever the displacement words are carried by g ↦ T g + c, transport
columns by T and symbols by T followed by adding c. -/
def transport {r s : J → V} (T : V ≃+ V) (c : V)
    (ht : ∀ i, s i = T (r i) + c) :
    {p // realization r p} ≃ {p // realization s p} where
  toFun p := ⟨(fun i => T (p.val.1 i),fun i => T (p.val.2 i) + c),
    T.injective.comp p.property.1,
    fun _ _ e => p.property.2.1 (T.injective (add_right_cancel e)), by
      intro i
      change T (p.val.2 i) + c - T (p.val.1 i) = _
      rw [add_sub_right_comm,← map_sub,p.property.2.2,ht]⟩
  invFun p := ⟨(fun i => T.symm (p.val.1 i),fun i => T.symm (p.val.2 i - c)),
    T.symm.injective.comp p.property.1,
    fun _ _ e => p.property.2.1 (sub_left_injective (T.symm.injective e)), by
      intro i
      change T.symm (p.val.2 i - c) - T.symm (p.val.1 i) = _
      rw [← map_sub, sub_right_comm, p.property.2.2,ht,add_sub_cancel_right,
          T.symm_apply_apply]⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext (funext fun i => T.symm_apply_apply _)
      (funext fun i => by simp)
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext (funext fun i => T.apply_symm_apply _)
      (funext fun i => by simp)

end Transport

end Primrose.Strategic
