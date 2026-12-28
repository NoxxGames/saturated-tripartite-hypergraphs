module

public import LemmaTen

@[expose] public section

/-!
# Lemma 10 for actual physical pins, including signed necessity (v10, equation (1))

The rows are I and both other parts are V. A matching of all rows is a pair of
bijections I ≃ V. A history is represented by its row set and the two chosen
coordinate maps on it. Order does not affect the residual vertex set.
-/

namespace Primrose
open Finset

namespace Ten

variable {I V : Type} [AddCommGroup V]

def offset (a : I → V) (i : I) (y z : V) : V := z - y - a i

def legal (a : I → V) (S : I → Finset V) (T : Finset I) (y z : I → V) : Prop :=
  Set.InjOn y (T : Set I) ∧ Set.InjOn z (T : Set I) ∧
    ∀ i ∈ T, offset a i (y i) (z i) ∈ S i

/-- No old perfect matching. Adding just the named physical triple suffices. -/
def physicalSaturated (a : I → V) (S : I → Finset V) : Prop :=
  (¬ ∃ y z : I ≃ V, ∀ i, offset a i (y i) (z i) ∈ S i) ∧
  ∀ (i : I) (b c : V), offset a i b c ∉ S i →
    ∃ y z : I ≃ V, ∀ j, offset a j (y j) (z j) ∈ S j ∨ (j = i ∧ y j = b ∧ z j = c)

variable {a : I → V} {S : I → Finset V} {T : Finset I} {y z : I → V} {i : I}

/-- A repair must use the inserted triple. Its other triples already occur in the board. -/
theorem repair_uses_insertion (hs : physicalSaturated a S) {b c : V}
    (hmiss : offset a i b c ∉ S i) :
    ∃ y z : I ≃ V, y i = b ∧ z i = c ∧ ∀ j, j ≠ i → offset a j (y j) (z j) ∈ S j := by
  obtain ⟨σ, τ, h⟩ := hs.2 i b c hmiss
  have old : ∀ j, j ≠ i → offset a j (σ j) (τ j) ∈ S j := by
    intro j hj
    exact (h j).resolve_right (fun he => hj he.1)
  have hh : offset a i (σ i) (τ i) ∉ S i := by
    intro hi
    apply hs.1
    refine ⟨σ, τ, fun j => ?_⟩
    by_cases he : j = i
    · subst j
      exact hi
    · exact old j he
  obtain ⟨_,hy,hz⟩ := (h i).resolve_left hh
  exact ⟨σ,τ,hy,hz,old⟩

variable [Fintype I] [Fintype V]

def target (a : I → V) : V := -(∑ i, a i)

theorem full_sum (a : I → V) (y z : I ≃ V) :
    ∑ i, offset a i (y i) (z i) = target a := by
  have hy : ∑ i, y i = ∑ x : V, x := y.sum_comp id
  have hz : ∑ i, z i = ∑ x : V, x := z.sum_comp id
  rw [target]
  simp only [offset, sum_sub_distrib, hy, hz, sub_self, zero_sub]

variable [DecidableEq I]

/-- The punctured genuine perfect matching supplies the algebraic selection.
No Hall converse at pinned positions is used. -/
theorem repair_selection (hs : physicalSaturated a S) (i : I) {u : V}
    (hu : u ∉ S i) :
    ∃ y z : I ≃ V, offset a i (y i) (z i) = u ∧
      (∀ j ∈ (univ : Finset I).erase i, offset a j (y j) (z j) ∈ S j) ∧
      ∑ j ∈ (univ : Finset I).erase i, offset a j (y j) (z j) = target a - u := by
  have eq : offset a i 0 (u + a i) = u := by simp [offset]
  obtain ⟨σ, τ, hy, hz, old⟩ := repair_uses_insertion hs (by rwa [eq] : offset a i 0 (u + a i) ∉ S i)
  have hi : offset a i (σ i) (τ i) = u := by rw [hy, hz, eq]
  refine ⟨σ, τ, hi, fun j hj => old j (mem_erase.mp hj).1, ?_⟩
  apply eq_sub_iff_add_eq.mpr
  rw [← hi, sum_erase_add _ (fun j => offset a j (σ j) (τ j)) (mem_univ i)]
  exact full_sum a σ τ

theorem repair_reach (hs : physicalSaturated a S) (i : I) {u : V} (hu : u ∉ S i) :
    reach S (univ.erase i) (target a - u) := by
  obtain ⟨σ,τ,_,h,h'⟩ := repair_selection hs i hu
  exact ⟨fun j => offset a j (σ j) (τ j), h, h'⟩

variable [DecidableEq V]

/-- The actual residual equations. Extend the signed weights by zero at deleted
vertices and at triples outside the support. Every remaining margin is one. -/
def signed (a : I → V) (S : I → Finset V) (T : Finset I) (y z : I → V) : Prop :=
  ∃ w : I → V → V → ℤ,
    (∀ i b c, w i b c ≠ 0 →
      i ∉ T ∧ b ∉ T.image y ∧ c ∉ T.image z ∧ offset a i b c ∈ S i) ∧
    (∀ i, (∑ b, ∑ c, w i b c) = if i ∈ T then 0 else 1) ∧
    (∀ b, (∑ i, ∑ c, w i b c) = if b ∈ T.image y then 0 else 1) ∧
    (∀ c, (∑ i, ∑ b, w i b c) = if c ∈ T.image z then 0 else 1)

omit [DecidableEq V] [Fintype V] in
private theorem margin {A : Type} [Fintype A] [DecidableEq A] (D : Finset A) (u : A → V) :
    (∑ i, (if i ∈ D then (0 : ℤ) else 1) • u i) =
    (∑ i, u i) - ∑ i ∈ D, u i := by
  calc
    _ = ∑ i, (u i - if i ∈ D then u i else 0) := by
      apply sum_congr rfl
      intro j _
      split <;> simp
    _ = _ := by rw [sum_sub_distrib, sum_ite_mem, univ_inter]

/-- Equation (1) is only a necessary condition. The weights may be negative. -/
theorem signed_charge (hpin : legal a S T y z) (hs : signed a S T y z) :
    target a - (∑ i ∈ T, offset a i (y i) (z i)) ∈ generated S (univ \ T) := by
  obtain ⟨w, hw, hr, hc, ht⟩ := hs
  have row : ∑ i, ∑ b, ∑ c, w i b c • a i = (∑ i, a i) - ∑ i ∈ T, a i := by
    simp only [← sum_smul, hr]
    exact margin T a
  have col : ∑ i, ∑ b, ∑ c, w i b c • b = (∑ b : V, b) - ∑ i ∈ T, y i := by
    rw [sum_comm]
    simp only [← sum_smul, hc]
    have h := margin (T.image y) (fun b => b)
    rw [sum_image hpin.1] at h
    exact h
  have symb : ∑ i, ∑ b, ∑ c, w i b c • c = (∑ c : V, c) - ∑ i ∈ T, z i := by
    have changeOrder : ∀ i, (∑ b, ∑ c, w i b c • c) = ∑ c, ∑ b, w i b c • c :=
      fun _ => sum_comm
    simp_rw [changeOrder]
    rw [sum_comm]
    simp only [← sum_smul, ht]
    have h := margin (T.image z) (fun c => c)
    rw [sum_image hpin.2.1] at h
    exact h
  let A := generated S (univ \ T)
  have charge : ∑ i, ∑ b, ∑ c, w i b c • offset a i b c ∈ A := by
    refine A.sum_mem fun i _ => A.sum_mem fun b _ => A.sum_mem fun c _ => ?_
    by_cases hv : w i b c = 0
    · rw [hv, zero_zsmul]
      exact A.zero_mem
    obtain ⟨hn,_,_,hmem⟩ := hw i b c hv
    apply A.zsmul_mem _ _
    exact AddSubgroup.subset_closure (k := {x | ∃ j ∈ univ \ T, x ∈ S j})
      ⟨i, mem_sdiff.mpr ⟨mem_univ i,hn⟩, hmem⟩
  have eq : (∑ i, ∑ b, ∑ c, w i b c • offset a i b c) =
      target a - (∑ i ∈ T, offset a i (y i) (z i)) := by
    simp only [offset, smul_sub, sum_sub_distrib, row, col, symb, target]
    abel
  rw [eq] at charge
  exact charge

/-- Raw allowed triples in the supplied chart. -/
def edges (a : I → V) (S : I → Finset V) : Finset (I × V × V) :=
  univ.filter (fun p => offset a p.1 p.2.1 p.2.2 ∈ S p.1)

omit [DecidableEq I] in
theorem edges_card (a : I → V) (S : I → Finset V) :
    (edges a S).card = Fintype.card V * ∑ i, (S i).card := by
  rw [edges, card_filter, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  have per_col : ∀ b : V, (∑ c, if offset a i b c ∈ S i then 1 else 0) = (S i).card := by
    intro b
    let e := (Equiv.subRight b).trans (Equiv.subRight (a i))
    have h := Fintype.sum_equiv e (fun c => if offset a i b c ∈ S i then (1 : ℕ) else 0)
      (fun u => if u ∈ S i then 1 else 0) (fun _ => rfl)
    simpa only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter] using h
  simp only [per_col, sum_const, card_univ, smul_eq_mul]

/-- This is the original (exact-length) hypothesis of Lemma 10, on physical
histories. The coordinates on unpinned rows are unused; no completion is requested. -/
def allSigned (a : I → V) (S : I → Finset V) (k : ℕ) : Prop :=
  ∀ T : Finset I, T.card = k → ∀ y z : I → V, legal a S T y z → signed a S T y z

omit [DecidableEq V] in
/-- For each new offset, the repair supplies the actual disjoint pins. Its charge
is the inserted offset, with no minus sign in any characteristic. -/
theorem repaired_history (hz : ∀ j, 0 ∈ S j) (hs : physicalSaturated a S)
    {u : V} (hu : u ∉ S i) (hi : i ∈ special S univ) :
    ∃ y z : I → V, legal a S ((special S univ).erase i) y z ∧
      ((special S univ).erase i).card = (special S univ).card - 1 ∧
      target a - (∑ j ∈ (special S univ).erase i, offset a j (y j) (z j)) = u := by
  obtain ⟨σ, τ, _, h, total⟩ := repair_selection hs i hu
  refine ⟨σ, τ, ⟨σ.injective.injOn, τ.injective.injOn, ?_⟩, card_erase_of_mem hi, ?_⟩
  · exact fun j hj => h j (pins_subset S univ i hj)
  · rw [pins_sum (S := S) (s := univ) (i := i)
        (f := fun j => offset a j (σ j) (τ j)) (fun j _ => hz j) h, total, sub_sub_cancel]

end Ten

open Ten

variable {I V : Type} [DecidableEq I] [Fintype I] [AddCommGroup V] [DecidableEq V] [Fintype V]
variable {a : I → V} {S : I → Finset V}

/-- The physical implication of Lemma 10, without assuming Hall, a sumset
equivalence, or legal realizability of arbitrary offset choices. -/
theorem lemma10_physical (hz : ∀ j, 0 ∈ S j) (hs : physicalSaturated a S)
    (hh : allSigned a S ((special S univ).card - 1)) {i : I} (hi : i ∈ special S univ) :
    AddSubgroup.closure (S i : Set V) = ⊤ := by
  apply top_unique
  intro u _
  by_cases hu : u ∈ S i
  · exact AddSubgroup.subset_closure hu
  obtain ⟨y,z,legal,hcard,charge⟩ := repaired_history hz hs hu hi
  have h := signed_charge legal (hh _ hcard y z legal)
  rw [charge] at h
  exact residual_le (s := univ) (S := S) (fun j _ => hz j) i h

/-- Every triple is counted in the actual support. Both occurrences of m
are displayed separately before identifying the two part sizes. -/
theorem lemma10_physical_count (hz : ∀ j, 0 ∈ S j) (hs : physicalSaturated a S)
    (hh : allSigned a S ((special S univ).card - 1)) :
    Fintype.card V * (Fintype.card I + (special S univ).card * generators V)
      ≤ (edges a S).card := by
  have h := sum_count (s := univ) (S := S) (d := generators V) (fun j _ => hz j)
    (fun j hj => row_count (hz j) (lemma10_physical hz hs hh hj))
  rw [card_univ] at h
  rw [edges_card]
  exact Nat.mul_le_mul_left _ h

/-- The manuscript's m(m + t d(G)) bound. With t=1 the all-history
hypothesis is exactly signed feasibility before any pins. -/
theorem lemma10_count {m t : ℕ} (hm : Fintype.card V = m) (hrows : Fintype.card I = m)
    (ht : (special S univ).card = t) (hz : ∀ j, 0 ∈ S j)
    (hs : physicalSaturated a S) (hh : allSigned a S (t - 1)) :
    m * (m + t * generators V) ≤ (edges a S).card := by
  rw [← ht] at hh
  simpa only [hm, hrows, ht] using lemma10_physical_count hz hs hh

/-- The second lower bound of Theorem 2 after the preceding pivot argument
has supplied the number of nonsingletons. -/
theorem lemma10_binary_physical_count [Module (ZMod 2) V] {d m : ℕ}
    (hd : Module.finrank (ZMod 2) V = d) (hm : Fintype.card V = m) (hr : Fintype.card I = m)
    (ht : (special S univ).card = d - 1) (hz : ∀ j, 0 ∈ S j)
    (hs : physicalSaturated a S) (hh : ∀ k ≤ d - 2, allSigned a S k) :
    m * (m + d * (d - 1)) ≤ (edges a S).card := by
  have hist : allSigned a S ((special S univ).card - 1) :=
    hh _ (by omega)
  have h := sum_count (s := univ) (S := S) (d := Module.finrank (ZMod 2) V)
    (fun j _ => hz j) (fun j hj => binary_row_count (hz j) (lemma10_physical hz hs hist hj))
  rw [card_univ, hd, ht, hr, Nat.mul_comm (d - 1) d] at h
  rw [edges_card, hm]
  exact Nat.mul_le_mul_left _ h

end Primrose
