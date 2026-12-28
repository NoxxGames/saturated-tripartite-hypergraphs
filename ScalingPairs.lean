module

public import ScalingSixteen

@[expose] public section

/-!
# Physical disjoint pairs in the two labelled side-16 systems

Classify signed feasibility using the surviving offset space. Count
physical pairs by their two rows and two offsets. Each such choice
represents 224 or 240 ordered column assignments. Finally forget the
order of the two physical edges using an exact two-to-one map.
-/

namespace Primrose.Scaling.Side16
open Finset Ten

/-- When two special rows are removed, exactly one choice in {0,4}
is the obstruction to a signed solution. -/
def bad (i j u w : V) : Bool :=
  decide (i ∈ active ∧ j ∈ active ∧ ¬ ((u = 0 ∨ u = v 4) ↔ (w = 0 ∨ w = v 4)))

private theorem coverTest : ∀ i ∈ active, ∀ j ∈ active, i ≠ j →
    ∀ x ∈ ({v 4, v 1, v 2, v 11} : Finset V),
      ∃ u ∈ strategic i, ∃ w ∈ strategic j, u + w = x := by decide

private theorem fullOfTwo {T : Finset V} (hc : 1 < (active \ T).card) :
    space strategic (univ \ T) = ⊤ := by
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hc
  obtain ⟨hai, hti⟩ := mem_sdiff.mp hi
  obtain ⟨haj, htj⟩ := mem_sdiff.mp hj
  apply top_unique
  rw [← switches_span namedBasis, namedSwitches]
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨u, hu, w, hw, rfl⟩ := coverTest i hai j haj hij x hx
  exact (space strategic _).add_mem
    (Pivot.enter (mem_sdiff.mpr ⟨mem_univ _, hti⟩) hu)
    (Pivot.enter (mem_sdiff.mpr ⟨mem_univ _, htj⟩) hw)

private def totals (A : Finset V) : Finset V :=
  (A.erase 0).powerset.image (fun T => ∑ t ∈ T, t)

private theorem activeTest :
    ∀ i ∈ active, ∀ j ∈ active, i ≠ j →
      ∀ q ∈ strategic i ×ˢ strategic j,
        v 12 - (q.1 + q.2) ∈ totals ((active \ {i, j}).biUnion strategic) ↔
        bad i j q.1 q.2 = false := by decide

private theorem lin_totals (x : V) (A : Finset V) : x ∈ lin A ↔ x ∈ totals A := by
  constructor
  · intro h
    obtain ⟨D, hD, hd⟩ := subset_sum_erase h
    exact mem_image.mpr ⟨D, mem_powerset.mpr hD, hd⟩
  · intro h
    obtain ⟨D, hD, rfl⟩ := mem_image.mp h
    exact (lin A).sum_mem (fun _ ht =>
      Submodule.subset_span (mem_erase.mp (mem_powerset.mp hD ht)).2)

private theorem activeSpace (T : Finset V) :
    space strategic (univ \ T) = lin ((active \ T).biUnion strategic) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i, hi, hx⟩
    by_cases ha : i ∈ active
    · exact Submodule.subset_span
        (mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨ha, (mem_sdiff.mp hi).2⟩, hx⟩)
    · simp only [active, mem_insert, mem_singleton, not_or] at ha
      rw [strategic, ite_eq_right ha.1, ite_eq_right ha.2.1, ite_eq_right ha.2.2,
        mem_singleton] at hx
      exact hx.symm ▸ Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
    exact Pivot.enter (mem_sdiff.mpr ⟨mem_univ i, (mem_sdiff.mp hi).2⟩) hx

/-- A nonspecial row in the pair leaves at least two special rows. -/
private theorem twoLeft {i j : V} (h : ¬ (i ∈ active ∧ j ∈ active)) :
    1 < (active \ {i, j}).card := by
  have h3 : active.card = 3 := by decide
  by_cases hi : i ∈ active
  · have hj : j ∉ active := fun hj => h ⟨hi, hj⟩
    have he : active \ {i, j} = active.erase i := by
      ext x
      by_cases hx : x = j
      · simp [hx, hj]
      · simp [hx, and_comm]
    rw [he, card_erase_of_mem hi, h3]
    decide
  · have hs : active.erase j ⊆ active \ {i, j} := by
      intro x hx
      obtain ⟨hne, ha⟩ := mem_erase.mp hx
      refine mem_sdiff.mpr ⟨ha, ?_⟩
      simp only [mem_insert, mem_singleton]
      rintro (rfl | hj)
      · exact hi ha
      · exact hne hj
    have hc := card_le_card hs
    rw [card_erase_eq_ite] at hc
    split at hc <;> omega

theorem strategicPairCharge {i j u w : V} (hij : i ≠ j) (hu : u ∈ strategic i)
    (hw : w ∈ strategic j) :
    v 12 - (u + w) ∈ space strategic (univ \ {i, j}) ↔ bad i j u w = false := by
  by_cases h : i ∈ active ∧ j ∈ active
  · rw [activeSpace, lin_totals]
    exact activeTest i h.1 j h.2 hij (u, w) (mem_product.mpr ⟨hu, hw⟩)
  rw [fullOfTwo (twoLeft h)]
  have hfalse : bad i j u w = false := decide_eq_false (fun he => h ⟨he.1, he.2.1⟩)
  exact iff_of_true (Submodule.mem_top) hfalse

/-- The signed test on any legal ordered pair, with genuine column
and symbol maps. No assumption that their offsets are neutral. -/
theorem pairSigned {i j : V} {y z : V → V} (hij : i ≠ j)
    (hl : legal base strategic {i, j} y z) :
    signed base strategic {i, j} y z ↔
      bad i j (offset base i (y i) (z i)) (offset base j (y j) (z j)) = false := by
  rw [← strategicPairCharge hij (hl.2.2 i (by simp)) (hl.2.2 j (by simp)),
    ← base_target, ← sum_pair (f := fun r => offset base r (y r) (z r)) hij]
  exact ⟨fun hs => generated_le_space _ _ (signed_charge hl hs),
    signed_of_space (Equiv.refl V) 0 unchanged (zero_allowed (Or.inl rfl)) hl
      (by rw [side, card_pair hij]; decide)⟩

theorem everySingle : everySigned base strategic 1 := by
  intro k hk T ht y z hl
  apply signed_of_space (Equiv.refl V) 0 unchanged (zero_allowed (Or.inl rfl)) hl
    (by rw [side]; omega)
  have h : 1 < (active \ T).card := by
    have hc := card_le_card_sdiff_add_card (s := active) (t := T)
    rw [show active.card = 3 by decide] at hc
    omega
  rw [fullOfTwo h]
  trivial

abbrev Triple := V × V × V
abbrev Rule := V → V → V → V → Bool

local instance tripleEq : DecidableEq Triple := inferInstance

def off (p : Triple) : V := offset base p.1 p.2.1 p.2.2

/-- Pairs of actual edges, ordered for the intermediate count. -/
def ordered (S : V → Finset V) : Finset (Triple × Triple) :=
  (edges base S ×ˢ edges base S).filter fun p =>
    p.1.1 ≠ p.2.1 ∧ p.1.2.1 ≠ p.2.2.1 ∧ p.1.2.2 ≠ p.2.2.2

def twoCols (p q : Triple) (i : V) : V := if i = p.1 then p.2.1 else q.2.1
def twoSyms (p q : Triple) (i : V) : V := if i = p.1 then p.2.2 else q.2.2

/-- Filter by failure of the actual integral equations, independently
of the later computational rule on offsets. -/
noncomputable def failures (S : V → Finset V) : Finset (Triple × Triple) := by
  classical
  exact (ordered S).filter fun p =>
    ¬ signed base S {p.1.1, p.2.1} (twoCols p.1 p.2) (twoSyms p.1 p.2)

private def chosen (S : V → Finset V) (P : Rule) : Finset (Triple × Triple) :=
  (ordered S).filter fun p => P p.1.1 p.2.1 (off p.1) (off p.2)

-- Keep the proof of the cardinality symbolic even for closed lists.
attribute [local irreducible] ordered failures chosen

variable {S : V → Finset V} {p q : Triple}

theorem mem_ordered : (p, q) ∈ ordered S ↔
    (off p ∈ S p.1 ∧ off q ∈ S q.1) ∧
      p.1 ≠ q.1 ∧ p.2.1 ≠ q.2.1 ∧ p.2.2 ≠ q.2.2 := by
  simp only [ordered, mem_filter, mem_product, edges, mem_univ, true_and, off]

theorem mem_failures : (p, q) ∈ failures S ↔ (p, q) ∈ ordered S ∧
    ¬ signed base S {p.1, q.1} (twoCols p q) (twoSyms p q) := by
  classical
  rw [failures, mem_filter]

theorem orderedLegal (h : (p, q) ∈ ordered S) :
    legal base S {p.1, q.1} (twoCols p q) (twoSyms p q) := by
  obtain ⟨⟨hp, hq⟩, hij, hy, hz⟩ := mem_ordered.mp h
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_pair, Set.injOn_pair]
    simp [twoCols, hij.symm, hy]
  · rw [coe_pair, Set.injOn_pair]
    simp [twoSyms, hij.symm, hz]
  intro i hi
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  · simpa [twoCols, twoSyms, off] using hp
  · simpa [twoCols, twoSyms, off, hij.symm] using hq

private theorem classified : failures strategic = chosen strategic bad := by
  ext ⟨p, q⟩
  rw [mem_failures, chosen, mem_filter]
  apply and_congr_right
  intro h
  have hij := ((mem_ordered (S := strategic) (p := p) (q := q)).mp h).2.1
  rw [pairSigned hij (orderedLegal h)]
  simp [twoCols, twoSyms, hij.symm, off]

theorem failureRows (h : (p, q) ∈ failures strategic) : p.1 ∈ active ∧ q.1 ∈ active := by
  rw [classified, chosen, mem_filter] at h
  have hb := of_decide_eq_true h.2
  exact ⟨hb.1, hb.2.1⟩

theorem universalNoFailure : failures universal = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨p, q⟩ h
  obtain ⟨h, hno⟩ := (mem_failures (S := universal) (p := p) (q := q)).mp h
  exact hno (universalEvery 2 le_rfl _ (card_pair (mem_ordered.mp h).2.1) _ _ (orderedLegal h))

/-- Forgetting the order gives a finite set of two-element edge sets. -/
def unordered (A : Finset (Triple × Triple)) : Finset (Finset Triple) :=
  A.image fun p => {p.1, p.2}

private theorem twice (A : Finset (Triple × Triple))
    (distinct : ∀ p q, (p, q) ∈ A → p ≠ q)
    (swap : ∀ p q, (p, q) ∈ A → (q, p) ∈ A) :
    A.card = (unordered A).card * 2 := by
  let f : Triple × Triple → Finset Triple := fun p => {p.1, p.2}
  rw [card_eq_sum_card_image f]
  apply sum_const_nat
  intro a ha
  obtain ⟨⟨p, q⟩, hp, rfl⟩ := mem_image.mp ha
  have he : {x ∈ A | f x = f (p, q)} = {(p, q), (q, p)} := by
    ext ⟨u, w⟩
    rw [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, h⟩
      have hs := congrArg (fun B : Finset Triple => (B : Set Triple)) h
      simp only [f, coe_pair, Set.pair_eq_pair_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h) <;> rw [h]
      · exact ⟨hp, rfl⟩
      · exact ⟨swap _ _ hp, by simp [f, pair_comm]⟩
  rw [he]
  exact card_pair (fun h => distinct _ _ hp (congrArg Prod.fst h))

private theorem swapOrdered (h : (p, q) ∈ ordered S) : (q, p) ∈ ordered S := by
  obtain ⟨⟨hp, hq⟩, hi, hy, hz⟩ := mem_ordered.mp h
  exact mem_ordered.mpr ⟨⟨hq, hp⟩, hi.symm, hy.symm, hz.symm⟩

private theorem distinctOrdered (h : (p, q) ∈ ordered S) : p ≠ q :=
  fun he => (mem_ordered.mp h).2.1 (congrArg Prod.fst he)

private theorem twiceFailures :
    (failures strategic).card = (unordered (failures strategic)).card * 2 := by
  apply twice
  · exact fun _ _ h => distinctOrdered (mem_failures.mp h).1
  intro p q h
  rw [classified, chosen, mem_filter] at h ⊢
  refine ⟨swapOrdered h.1, ?_⟩
  have hb := of_decide_eq_true h.2
  exact decide_eq_true ⟨hb.2.1, hb.1, fun he => hb.2.2 he.symm⟩

section Counting

private def weight (d e : V) : ℕ := 16 * (14 + if d = e then 1 else 0)

private def compressed (S : V → Finset V) (P : V → V → V → V → Bool) : ℕ :=
  ∑ i : V, ∑ j ∈ univ.erase i, ∑ u ∈ S i, ∑ w ∈ S j,
    if P i j u w then weight (base i + u) (base j + w) else 0

/-- After choosing column y, its two exclusions for the next column
are y itself and the column that would give the same symbol. -/
private def columns (d e : V) : Finset (Σ _ : V, V) :=
  univ.sigma fun y => univ \ {y, y + d - e}

private theorem mem_columns {d e y z : V} :
    (⟨y, z⟩ : Σ _ : V, V) ∈ columns d e ↔ y ≠ z ∧ y + d ≠ z + e := by
  simp only [columns, mem_sigma, mem_univ, mem_sdiff, mem_insert, mem_singleton, true_and,
    not_or, eq_sub_iff_add_eq]
  exact and_congr ne_comm ne_comm

private theorem columns_card (d e : V) : (columns d e).card = weight d e := by
  unfold columns weight
  rw [card_sigma, ← side, ← card_univ]
  apply sum_const_nat
  intro y _
  rw [card_univ_sdiff, side]
  by_cases h : d = e
  · simp [h]
  have hne : y ≠ y + d - e := by
    intro he
    exact h (add_left_cancel (eq_sub_iff_add_eq.mp he)).symm
  rw [card_pair hne, ite_eq_right h]

/-- Number of choices of columns for fixed displacements in distinct rows. -/
theorem columnChoices (d e : V) :
    ((univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ p.1 + d ≠ p.2 + e)).card =
      16 * (14 + if d = e then 1 else 0) := by
  refine Eq.trans ?_ (columns_card d e)
  apply card_nbij' (fun p => ⟨p.1, p.2⟩) (fun p => (p.1, p.2))
  · intro p hp
    exact mem_columns.mpr (mem_filter.mp hp).2
  · rintro ⟨y, z⟩ hp
    exact mem_filter.mpr ⟨mem_univ _, mem_columns.mp hp⟩
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

private abbrev Code := Σ _ : V, Σ _ : V, Σ _ : V, Σ _ : V, Σ _ : V, V

/-- Two rows, two offsets, two columns. Symbols are determined. -/
private def records (S : V → Finset V) (P : Rule) : Finset Code :=
  univ.sigma fun i => (univ.erase i).sigma fun j =>
    (S i).sigma fun u => (S j).sigma fun w =>
      if P i j u w then columns (base i + u) (base j + w) else ∅

private def encode (x : Triple × Triple) : Code :=
  ⟨x.1.1, x.2.1, off x.1, off x.2, x.1.2.1, x.2.2.1⟩

private def decode : Code → Triple × Triple
  | ⟨i, j, u, w, y, z⟩ => ((i, y, y + (base i + u)), (j, z, z + (base j + w)))

private theorem symbol_off (p : Triple) : p.2.1 + (base p.1 + off p) = p.2.2 := by
  unfold off offset
  abel

private theorem decode_encode (x : Triple × Triple) : decode (encode x) = x := by
  simp only [decode, encode, symbol_off]

private theorem encode_decode (x : Code) : encode (decode x) = x := by
  have h (i y u : V) : off (i, y, y + (base i + u)) = u := by
    change y + (base i + u) - y - base i = u
    abel
  obtain ⟨i, j, u, w, y, z⟩ := x
  simp only [decode, encode, h]

private theorem encoded {P : Rule} (x : Triple × Triple) :
    x ∈ chosen S P ↔ encode x ∈ records S P := by
  obtain ⟨p, q⟩ := x
  simp only [chosen, mem_filter, mem_ordered, encode, records, mem_sigma, mem_univ,
    mem_erase, true_and, and_true]
  constructor
  · rintro ⟨⟨⟨hp, hq⟩, hi, hy, hz⟩, hP⟩
    refine ⟨hi.symm, hp, hq, ?_⟩
    rw [ite_eq_left hP, mem_columns, symbol_off, symbol_off]
    exact ⟨hy, hz⟩
  · rintro ⟨hi, hp, hq, h⟩
    split at h
    · rw [mem_columns, symbol_off, symbol_off] at h
      exact ⟨⟨⟨hp, hq⟩, hi.symm, h⟩, by assumption⟩
    · exact (notMem_empty _ h).elim

private theorem compressed_eq (S : V → Finset V) (P : Rule) :
    (chosen S P).card = compressed S P := by
  have bij : (chosen S P).card = (records S P).card := by
    apply card_nbij' encode decode
    · exact fun x h => (encoded x).mp h
    · intro x h
      apply (encoded (decode x)).mpr
      rw [encode_decode]
      exact h
    · exact fun x _ => decode_encode x
    · exact fun x _ => encode_decode x
  rw [bij]
  simp only [records, card_sigma, compressed]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
  split
  · exact columns_card _ _
  · rfl

private theorem all_compressed (S : V → Finset V) :
    (ordered S).card = compressed S (fun _ _ _ _ => true) := by
  rw [← compressed_eq, chosen]
  simp

private theorem twiceOrdered (S : V → Finset V) :
    (ordered S).card = (unordered (ordered S)).card * 2 :=
  twice _ (fun _ _ h => distinctOrdered h) (fun _ _ h => swapOrdered h)

/-- Counts of unordered disjoint physical pairs, and of those pairs
whose residues fail the signed margin equations. -/
theorem pairCounts :
    (unordered (ordered strategic)).card = 63328 ∧
    (unordered (failures strategic)).card = 5408 ∧
    (unordered (ordered universal)).card = 78208 ∧
    (unordered (failures universal)).card = 0 := by
  have hs := twiceOrdered strategic
  have hu := twiceOrdered universal
  have hf := twiceFailures
  have h1 : compressed strategic (fun _ _ _ _ => true) = 126656 := by decide
  have h2 : compressed universal (fun _ _ _ _ => true) = 156416 := by decide
  have h3 : compressed strategic bad = 10816 := by decide
  rw [all_compressed, h1] at hs
  rw [all_compressed, h2] at hu
  have hbad : (failures strategic).card = 10816 := by rw [classified, compressed_eq, h3]
  rw [hbad] at hf
  rw [universalNoFailure]
  have h0 : (unordered ∅).card = 0 := by simp [unordered]
  omega

/-- With the row order fixed, each unordered pair on those two rows
has exactly one possible orientation. -/
noncomputable def onRows (i j : V) : Finset (Triple × Triple) :=
  (failures strategic).filter (fun p => p.1.1 = i ∧ p.2.1 = j)

private theorem onRows_card (i j : V) (hne : i ≠ j) :
    (onRows i j).card = ∑ u ∈ strategic i, ∑ w ∈ strategic j,
      if bad i j u w then weight (base i + u) (base j + w) else 0 := by
  let P : Rule := fun r t u w => if r = i ∧ t = j then bad r t u w else false
  have h : onRows i j = chosen strategic P := by
    ext ⟨p, q⟩
    simp only [onRows, classified, chosen, mem_filter, P]
    split
    · rename_i he
      exact and_iff_left he
    · rename_i he
      simp [he]
  rw [h, compressed_eq, compressed, sum_eq_single_of_mem i (mem_univ i)]
  · rw [sum_eq_single_of_mem j (mem_erase.mpr ⟨hne.symm, mem_univ j⟩)]
    · simp [P]
    · intro k _ hk
      simp [P, hk]
  · intro k _ hk
    simp [P, hk]

theorem failuresByRows :
    (onRows (v 1) (v 2)).card = 1808 ∧ (onRows (v 1) (v 4)).card = 1808 ∧
    (onRows (v 2) (v 4)).card = 1792 := by
  rw [onRows_card _ _ (by decide), onRows_card _ _ (by decide), onRows_card _ _ (by decide)]
  decide

end Counting

section NamedResidues

theorem namedSpaces :
    space strategic (univ \ pins) = lin {v 4, v 3, v 11} ∧
    space universal (univ \ pins) = ⊤ := by
  refine ⟨?_, universalSpan pins pins_card.le⟩
  have h : (active \ pins).biUnion strategic = {0, v 4, v 3, v 11} := by decide
  rw [activeSpace, h, lin, coe_insert, Submodule.span_insert_zero]

/-- Remaining physical edges after the specified second symbol. -/
def remaining (S : V → Finset V) (s : V) : Finset Triple :=
  (edges base S).filter fun p =>
    p.1 ∉ pins ∧ p.2.1 ∉ pins.image col ∧ p.2.2 ∉ pins.image (sym s)

private def blocked (s d : V) : Finset V :=
  pins.image col ∪ (pins.image (sym s)).image (fun z => z - d)

private theorem liveColumn {s d y : V} : y ∉ blocked s d ↔
    y ∉ pins.image col ∧ y + d ∉ pins.image (sym s) := by
  simp only [blocked, mem_union, not_or]
  have h : y ∈ (pins.image (sym s)).image (fun z => z - d) ↔ y + d ∈ pins.image (sym s) := by
    rw [mem_image]
    simp only [sub_eq_iff_eq_add, exists_eq_right]
  rw [h]

private theorem remaining_count (S : V → Finset V) (s : V) :
    (remaining S s).card = ∑ i ∈ univ \ pins, ∑ u ∈ S i,
      (16 - (blocked s (base i + u)).card) := by
  let A : Finset (Σ _ : V, Σ _ : V, V) := (univ \ pins).sigma fun i =>
    (S i).sigma fun u => univ \ blocked s (base i + u)
  let record (p : Triple) : Σ _ : V, Σ _ : V, V := ⟨p.1, off p, p.2.1⟩
  let edge : (Σ _ : V, Σ _ : V, V) → Triple :=
    fun ⟨i, u, y⟩ => (i, y, y + (base i + u))
  have hf (p : Triple) : p ∈ remaining S s ↔ record p ∈ A := by
    simp only [remaining, edges, mem_filter, mem_univ, true_and, A, record, mem_sigma,
      mem_sdiff, liveColumn, symbol_off]
    exact and_left_comm
  have inv (x : Σ _ : V, Σ _ : V, V) : record (edge x) = x := by
    obtain ⟨i, u, y⟩ := x
    have h : off (i, y, y + (base i + u)) = u := by
      change y + (base i + u) - y - base i = u
      abel
    simp only [record, edge, h]
  have eq : (remaining S s).card = A.card := by
    apply card_nbij' record edge
    · exact fun p hp => (hf p).mp hp
    · intro x hx
      exact (hf _).mpr (by rw [inv]; exact hx)
    · intro p _
      simp only [edge, record, symbol_off]
    · exact fun x _ => inv x
  rw [eq]
  simp only [A, card_sigma, card_univ_sdiff, side]

/-- The residual edge totals in the side-16 supplement, proved without
expanding the physical edge sets. -/
theorem remainingCounts :
    (remaining strategic (v 2)).card = 207 ∧ (remaining strategic (v 0)).card = 206 ∧
    (remaining universal (v 2)).card = 220 ∧ (remaining universal (v 0)).card = 218 := by
  simp only [remaining_count]
  decide

end NamedResidues

end Primrose.Scaling.Side16
