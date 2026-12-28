module

public import Theorem11
public import Clap

@[expose] public section

/-!
# Section 7. Physical counts and translation of repairs

A class is a pair of a row and an actual displacement, represented
at column zero. Its offset still depends on the baseline of the row.
-/

namespace Primrose.Scaling.Examples
open Finset Ten ProductRows

section Physical

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def presentClasses (a : G → G) (S : G → Finset G) : Finset (G × G) :=
  univ.filter fun p => p.2 - a p.1 ∈ S p.1

def missingClasses (a : G → G) (S : G → Finset G) : Finset (G × G) :=
  univ \ presentClasses a S

variable {a : G → G} {S : G → Finset G}

theorem missing_iff (i h : G) :
    (i, h) ∈ missingClasses a S ↔ h - a i ∉ S i := by
  simp [missingClasses, presentClasses]

theorem physical_iff (i y z : G) :
    (i, y, z) ∈ univ \ edges a S ↔ (i, z - y) ∈ missingClasses a S := by
  simp only [mem_sdiff, edges, mem_filter, mem_univ, true_and, missing_iff]
  rfl

theorem present_count (a : G → G) (S : G → Finset G) :
    (presentClasses a S).card = ∑ i, (S i).card := by
  rw [presentClasses, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have h := Fintype.sum_equiv (Equiv.subRight (a i))
    (fun d => if d - a i ∈ S i then (1 : ℕ) else 0)
    (fun u => if u ∈ S i then 1 else 0) (fun _ => rfl)
  simpa only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter] using h

/-- Each missing class has one pair of permutations at column zero.
Translating that same pair realizes every column, and the inserted
physical triple is the unique edge outside the original support. -/
def ClassRepairs (a : G → G) (S : G → Finset G) : Prop :=
  ∀ i h, (i, h) ∈ missingClasses a S →
    ∃ Y Z : G ≃ G, Y i = 0 ∧ Z i = h ∧
      ∀ t : G,
        let Y' := Y.trans (Equiv.addRight t)
        let Z' := Z.trans (Equiv.addRight t)
        Y' i = t ∧ Z' i = h + t ∧
        ∀ j, (j, Y' j, Z' j) ∈ edges a S ↔ j ≠ i

theorem translate_repairs (hs : physicalSaturated a S) : ClassRepairs a S := by
  intro i h hm
  have miss := (missing_iff i h).mp hm
  have h0 : offset a i 0 h ∉ S i := by simpa only [offset, sub_zero] using miss
  obtain ⟨Y, Z, hy, hz, old⟩ := repair_uses_insertion hs h0
  refine ⟨Y, Z, hy, hz, ?_⟩
  intro t
  change Y i + t = t ∧ Z i + t = h + t ∧ ∀ j, (j, Y j + t, Z j + t) ∈ edges a S ↔ j ≠ i
  refine ⟨by rw [hy, zero_add], by rw [hz], ?_⟩
  intro j
  simp only [edges, mem_filter, mem_univ, true_and]
  rw [offset, add_sub_add_right_eq_sub]
  constructor
  · intro hmem he
    subst j
    rw [hy, hz, sub_zero] at hmem
    exact miss hmem
  · exact old j

/-- Physical, game and margin checks on one fixed labelled support.
The class count is independent of the triple count. -/
structure Checked (a : G → G) (S : G → Finset G) (m k present classes absent : ℕ) : Prop where
  side : Fintype.card G = m
  resistant : Resistant a S k
  depth : firstRejects a S (k + 1)
  certs : Host.certs (Host.chart a id id S) k
  pins : Clap.passesAll (Host.chart a id id S) k
  edgeCount : (edges a S).card = present
  classCount : (missingClasses a S).card = classes
  missingCount : (univ \ edges a S).card = absent
  classSize : absent = m * classes
  repairs : ClassRepairs a S

theorem checkCounts {m k n : ℕ} (hm : Fintype.card G = m) (hz : ∀ i, 0 ∈ S i)
    (hr : Resistant a S k) (hk : 2 * k ≤ m) (hn : (∑ i, (S i).card) = n) :
    Checked a S m k (m * n) (m * m - n) (m * m * m - m * n) := by
  have hp := hr.2.2.2.1
  have hsig := hr.2.2.2.2.1
  have ec : (edges a S).card = m * n := by rw [edges_card, hm, hn]
  refine ⟨hm, hr, hr.2.2.1, Host.unpadded hp hsig,
    Clap.ordinary hz (by rw [hm]; exact hk) hp hsig, ec, ?_, ?_, ?_, translate_repairs hr.1⟩
  · rw [missingClasses, card_univ_sdiff, present_count, hn, Fintype.card_prod, hm]
  · rw [card_univ_sdiff, ec, Fintype.card_prod, Fintype.card_prod, hm, Nat.mul_assoc]
  · rw [Nat.mul_sub_left_distrib, Nat.mul_assoc]

/-- Specialize the column-zero witness to an arbitrary missing triple. -/
theorem Checked.repairAt {m k present classes absent : ℕ}
    (hc : Checked a S m k present classes absent) (i y z : G)
    (h : ¬ member a S i y z) :
    ∃ Y Z : G ≃ G, Y i = y ∧ Z i = z ∧
      ∀ j, member a S j (Y j) (Z j) ↔ j ≠ i := by
  have hm : (i, z - y) ∈ missingClasses a S := (missing_iff i (z - y)).mpr h
  obtain ⟨Y, Z, _, _, ht⟩ := hc.repairs i (z - y) hm
  obtain ⟨hy, hz, hj⟩ := ht y
  rw [sub_add_cancel] at hz
  simp only [edges, mem_filter, mem_univ, true_and] at hj
  exact ⟨Y.trans (Equiv.addRight y), Z.trans (Equiv.addRight y), hy, hz, hj⟩

end Physical

section Product

variable {J : Type} [Fintype J] [DecidableEq J] {q : J → ℕ} [∀ j, NeZero (q j)]

theorem grid_card (q : J → ℕ) [∀ j, NeZero (q j)] :
    Fintype.card (Grid q) = ∏ j, q j := by
  simp [Grid, Fintype.card_pi, ZMod.card]

/-- On these odd grids negation fixes the sum and no nonzero element
is killed by doubling. This computes the actual replacement at zero. -/
theorem change_zero (q : J → ℕ) [∀ j, NeZero (q j)]
    (odd : ∀ j, ∀ t : ZMod (q j), t + t = 0 → t = 0) :
    Construction.change (missing q) 0 = -missing q := by
  have h : -(∑ x : Grid q, x) = ∑ x : Grid q, x := by
    rw [← sum_neg_distrib]
    exact Equiv.sum_comp (Equiv.neg (Grid q)) (fun x => x)
  have hz : (∑ x : Grid q, x) = 0 := by
    funext j
    exact odd j _ (congrFun (neg_eq_iff_add_eq_zero.mp h) j)
  rw [Construction.change, Function.update_self, hz, sub_zero]

/-- The row map r specifies the single interval for each coordinate.
An empty set of assigned coordinates gives the neutral singleton. -/
def lists (q : J → ℕ) [∀ j, NeZero (q j)] (R : Finset (Grid q)) (r : J → Grid q)
    (i : Grid q) : Finset (Grid q) :=
  if i ∈ R then axes q else
    insert 0 ((univ.filter fun j => r j = i).biUnion fun j => segment q j (q j - 2))

variable {R : Finset (Grid q)} {r : J → Grid q}

omit [∀ j, NeZero (q j)] in
private theorem unique_label (hr : Function.Injective r) (j : J) :
    (univ.filter fun k => r k = r j) = {j} := by
  ext k
  simp [hr.eq_iff]

theorem list_root (r : J → Grid q) {i : Grid q} (hi : i ∈ R) :
    lists q R r i = axes q := ite_eq_left hi

theorem list_segment (hr : Function.Injective r) (j : J) (h : r j ∉ R) :
    lists q R r (r j) = segment q j (q j - 2) := by
  rw [lists, ite_eq_right h, unique_label hr j, singleton_biUnion, insert_eq_of_mem (seg_zero _ _)]

theorem list_rest {i : Grid q} (hi : i ∉ R) (h : ∀ j, i ≠ r j) :
    lists q R r i = {0} := by
  have hem : (univ.filter fun j => r j = i) = ∅ := by
    ext j
    simp [(h j).symm]
  rw [lists, ite_eq_right hi, hem]
  simp

def placed (hd : 2 ≤ Fintype.card J) (hq : ∀ j, 3 ≤ q j)
    (hc : R.card = Fintype.card J - 1) (hr : Function.Injective r) (hs : ∀ j, r j ∉ R) :
    Layout (Grid q) J q 1 (lists q R r) where
  roots := R
  part := fun j => {r j}
  W := fun i => ∑ j ∈ univ.filter (fun j => r j = i), q j - 2
  dim := hd
  pos := le_rfl
  cap := hq
  rootSize := hc
  size := fun _ => card_singleton _
  dis := fun j => disjoint_singleton_right.mpr (hs j)
  pairwise := by
    intro j k h
    simp [hr.eq_iff, h]
  widths := by
    intro j
    rw [sum_singleton, unique_label hr j, sum_singleton]
  positive := by
    intro j i hi
    rw [mem_singleton.mp hi, unique_label hr j, sum_singleton]
    have := hq j
    omega
  top := fun _ hi => list_root r hi
  low := by
    intro j i hi
    rw [mem_singleton.mp hi, unique_label hr j, sum_singleton, list_segment hr j (hs j)]
  rest := fun _ hi h => list_rest hi (fun j hj => h j (mem_singleton.mpr hj))

theorem product_transfer {S : Grid q → Finset (Grid q)} {k : ℕ}
    (P : Layout (Grid q) J q 1 S) (j : J) (hj : -axis q j 1 ∈ P.roots)
    (hk : Fintype.card J - 1 = k) (hsize : 4*k + 3 ≤ Fintype.card (Grid q)) :
    Resistant (Construction.change (missing q)) S k := by
  have hn : axis q j 1 ≠ 0 := by
    intro h
    exact Cyclic.one_not_zero (by have := P.qbig j; omega : 2 ≤ q j)
      (inj j (h.trans (map_zero _).symm))
  have he : axis q j 1 ∈ S (-axis q j 1) := by rw [P.top _ hj]; exact axis_mem _ _
  refine transfer (a := Construction.change (missing q)) (Equiv.refl _) 0
    (fun _ hi => Construction.outside _ hi) P.zero ?_
    (Construction.complete _ P.zero hn he) hsize ?_ ?_
  · rw [Construction.target_change]
    exact P.sat
  · intro T ht
    exact P.generated_full T (by omega)
  · rw [Construction.target_change, ← hk]
    exact P.rejection

end Product

end Primrose.Scaling.Examples
