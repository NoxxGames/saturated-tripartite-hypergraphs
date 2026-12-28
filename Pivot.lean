module

public import Model
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Fixed row pivots for binary allowances

This proof supplies the particular spanning implication of the partial independent
transversal formula used on page 12 of the manuscript.  No transversal theorem
is assumed. A free subspace models contraction without changing the ambient type.

All statements here concern the row-only signed game of Model.  A recovered
selection uses the original lists. It need not preserve any particular physical
column or symbol pair.
-/

namespace Primrose

open Finset Module

namespace Pivot

variable {I V : Type} [DecidableEq I] [AddCommGroup V] [Module (ZMod 2) V]
variable {S : I → Finset V} {s t : Finset I} {x y : V}

omit [DecidableEq I] in
lemma enter {i : I} (hi : i ∈ s) (hx : x ∈ S i) : x ∈ space S s :=
  Submodule.subset_span ⟨i, hi, hx⟩

omit [DecidableEq I] in
lemma mono (ht : t ⊆ s) : space S t ≤ space S s := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨i, hi, hx⟩
  exact enter (ht hi) hx

omit [DecidableEq I] in
lemma empty_space (S : I → Finset V) : space S ∅ = ⊥ := by
  simp [space]

lemma union_space (S : I → Finset V) (s t : Finset I) :
    space S (s ∪ t) = space S s ⊔ space S t := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro x ⟨i, hi, hx⟩
    rcases mem_union.mp hi with hs | ht
    · exact Submodule.mem_sup_left (enter hs hx)
    · exact Submodule.mem_sup_right (enter ht hx)
  · exact sup_le (mono subset_union_left) (mono subset_union_right)

omit [DecidableEq I] [Module (ZMod 2) V] in
lemma zero_choice (hz : ∀ i ∈ s, (0 : V) ∈ S i) : reach S s 0 :=
  ⟨fun _ => 0, hz, by simp⟩

omit [Module (ZMod 2) V] in
lemma combine (disj : Disjoint s t) (hx : reach S s x) (hy : reach S t y) :
    reach S (s ∪ t) (x + y) := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  let u : I → V := fun i => if i ∈ s then f i else g i
  have hs : ∀ i ∈ s, u i = f i := fun i hi => ite_eq_left hi
  have ht : ∀ i ∈ t, u i = g i := fun i hi =>
    ite_eq_right (fun h => disjoint_left.mp disj h hi)
  refine ⟨u, ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with h | h
    · rw [hs i h]
      exact hf i h
    · rw [ht i h]
      exact hg i h
  · rw [sum_union disj, sum_congr rfl hs, sum_congr rfl ht]

omit [Module (ZMod 2) V] in
lemma restore {i : I} (hi : i ∈ s) (hx : reach S (s.erase i) x) (hy : y ∈ S i) :
    reach S s (x + y) := by
  have h : reach S {i} y := by
    exact ⟨fun _ => y, by simpa using hy, by simp⟩
  have ds : Disjoint (s.erase i) {i} := by simp
  have hp := combine ds hx h
  rw [show s.erase i ∪ {i} = s by simpa using insert_erase hi] at hp
  exact hp

omit [DecidableEq I] in
lemma binary_line {i : I} (hzero : (0 : V) ∈ S i) (hx : x ∈ S i)
    (hy : y ∈ Submodule.span (ZMod 2) ({x} : Set V)) : y ∈ S i := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have h := a.val_lt
  rw [← ZMod.natCast_zmod_val a]
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with h'|h' <;> simp [h', hzero, hx]

variable [FiniteDimensional (ZMod 2) V]

/-- A target reachable modulo U can use any vector in U at zero cost. -/
def covers (S : I → Finset V) (s : Finset I) (U : Submodule (ZMod 2) V) : Prop :=
  ∀ x ∈ U ⊔ space S s, ∃ y, reach S s y ∧ x - y ∈ U

/-- The dimension obstruction with a free initial space. -/
def feasible (S : I → Finset V) (s : Finset I) (U : Submodule (ZMod 2) V) : Prop :=
  ∀ t ⊆ s, finrank (ZMod 2) ↥(U ⊔ space S s) + t.card ≤
    finrank (ZMod 2) ↥(U ⊔ space S t) + s.card

omit [DecidableEq I] in
lemma enlarge {U W : Submodule (ZMod 2) V} (h : U ≤ W) (hx : x ∈ W) (hn : x ∉ U) :
    finrank (ZMod 2) U < finrank (ZMod 2) W := by
  refine lt_of_le_of_ne (Submodule.finrank_mono h) ?_
  intro hEq
  apply hn
  rwa [Submodule.eq_of_le_of_finrank_eq h hEq]

omit [FiniteDimensional (ZMod 2) V] in
lemma split {U : Submodule (ZMod 2) V} (ht : t ⊆ s) (h1 : covers S t U)
    (h2 : covers S (s \ t) (U ⊔ space S t)) : covers S s U := by
  intro x hx
  have he : U ⊔ space S t ⊔ space S (s \ t) = U ⊔ space S s := by
    rw [sup_assoc, ← union_space, union_sdiff_of_subset ht]
  obtain ⟨y,hy,hxy⟩ := h2 x (he.symm ▸ hx)
  obtain ⟨z,hz,hz'⟩ := h1 _ hxy
  have h := combine sdiff_disjoint hy hz
  rw [sdiff_union_of_subset ht] at h
  exact ⟨y + z, h, by rwa [sub_add_eq_sub_sub]⟩

/- Contract one available direction. Lifting a solution needs only the
zero choice or this single vector, since the ground field is binary. -/
omit [FiniteDimensional (ZMod 2) V] in
lemma contract {i : I} (hi : i ∈ s) {U : Submodule (ZMod 2) V}
    (hz : (0 : V) ∈ S i) {v : V} (hv : v ∈ S i)
    (he : (U ⊔ Submodule.span (ZMod 2) ({v} : Set V)) ⊔ space S (s.erase i) =
      U ⊔ space S s)
    (hc : covers S (s.erase i) (U ⊔ Submodule.span (ZMod 2) ({v} : Set V))) :
    covers S s U := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hc x (he.symm ▸ hx)
  obtain ⟨u,hu,w,hw,h⟩ := Submodule.mem_sup.mp hxy
  refine ⟨y + w, restore hi hy (binary_line hz hv hw), ?_⟩
  rwa [sub_add_eq_sub_sub, ← h, add_sub_cancel_right]

/-- The sufficient half of the independent-transversal criterion,
with the free subspace carried by the induction. -/
theorem cover_of_feasible (S : I → Finset V) (s : Finset I)
    (U : Submodule (ZMod 2) V)
    (hz : ∀ i ∈ s, (0 : V) ∈ S i) (hf : feasible S s U) :
    covers S s U := by
  induction s using Finset.strongInductionOn generalizing U with
  | _ s ih =>
    by_cases ht : ∃ t : Finset I, t ⊂ s ∧ t.Nonempty ∧
        finrank (ZMod 2) ↥(U ⊔ space S s) + t.card =
        finrank (ZMod 2) ↥(U ⊔ space S t) + s.card
    · obtain ⟨t, hts, ht, htight⟩ := ht
      apply split hts.1
      · apply ih t hts U (fun j hj => hz _ (hts.1 hj))
        intro w hw
        have a := hf w (hw.trans hts.1)
        omega
      · apply ih _ (sdiff_ssubset hts.1 ht) _ (fun j hj => hz _ (sdiff_subset hj))
        intro w hw
        have hws : w ⊆ s := hw.trans sdiff_subset
        have hdis : Disjoint t w := disjoint_sdiff.mono_right hw
        have a := hf (t ∪ w) (union_subset hts.1 hws)
        rw [card_union_of_disjoint hdis] at a
        rw [sup_assoc, ← union_space, union_sdiff_of_subset hts.1,
          sup_assoc U (space S t) (space S w), ← union_space]
        have := card_sdiff_add_card_eq_card hts.1
        omega
    · by_cases hall : space S s ≤ U
      · intro x hx
        rw [sup_eq_left.mpr hall] at hx
        exact ⟨0, zero_choice hz, by rwa [sub_zero]⟩
      have witness : ∃ i ∈ s, ∃ v ∈ S i, v ∉ U := by
        by_contra h
        apply hall
        refine Submodule.span_le.mpr ?_
        rintro v ⟨i, hi, hv⟩
        by_contra hn
        exact h ⟨i,hi,v,hv,hn⟩
      obtain ⟨i,hi,v,hv,hvu⟩ := witness
      let W := U ⊔ Submodule.span (ZMod 2) ({v} : Set V)
      have hUW : U ≤ W := le_sup_left
      have hWv : v ∈ W := Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
      have hWU : W ≤ U ⊔ space S s := by
        refine sup_le le_sup_left ?_
        exact (Submodule.span_singleton_le_iff_mem _ _).mpr
          (Submodule.mem_sup_right (enter hi hv))
      have hmono : ∀ t : Finset I, U ⊔ space S t ≤ W ⊔ space S t :=
        fun t => sup_le_sup hUW le_rfl
      have hstep : ∀ t ⊆ s.erase i, finrank (ZMod 2) ↥(U ⊔ space S s) + t.card ≤
          finrank (ZMod 2) ↥(W ⊔ space S t) + (s.erase i).card := by
        intro t hsub
        have hts : t ⊂ s := (ssubset_iff_of_subset (hsub.trans (erase_subset i s))).mpr
          ⟨i, hi, fun h => notMem_erase i s (hsub h)⟩
        have a := hf t hts.1
        have b := card_erase_add_one hi
        have l := Submodule.finrank_mono (hmono t)
        by_cases hn : t.Nonempty
        · have neq : finrank (ZMod 2) ↥(U ⊔ space S s) + t.card ≠
              finrank (ZMod 2) ↥(U ⊔ space S t) + s.card :=
            fun e => ht ⟨t,hts,hn,e⟩
          omega
        · have he : t = ∅ := not_nonempty_iff_eq_empty.mp hn
          subst t
          rw [empty_space, sup_bot_eq] at a ⊢
          have hu := enlarge hUW hWv hvu
          omega
      have hle : W ⊔ space S (s.erase i) ≤ U ⊔ space S s :=
        sup_le hWU (le_sup_of_le_right (mono (erase_subset i s)))
      have hfull : W ⊔ space S (s.erase i) = U ⊔ space S s := by
        have a := hstep _ (Subset.refl _)
        have b := Submodule.finrank_mono hle
        exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
      apply contract hi (hz i hi) hv hfull
      apply ih _ (erase_ssubset hi) W (fun j hj => hz j (mem_of_mem_erase hj))
      intro t hsub
      rw [hfull]
      exact hstep t hsub

omit [DecidableEq I] [FiniteDimensional (ZMod 2) V] in
lemma exact_of_covers_bot (hc : covers S s ⊥) : ∀ z ∈ space S s, reach S s z := by
  intro z hz
  obtain ⟨w, hw, eq⟩ := hc z (Submodule.mem_sup_right hz)
  have he : z = w := sub_eq_zero.mp (by simpa using eq)
  exact he.symm ▸ hw

/-- Pick a minimum of rank plus the number of rows outside the core.
Each target in the inside span can be attained by the inside rows.
The outside cost is strictly below the total rank in the nontrivial case. -/
theorem covered_core (hz : ∀ i ∈ s, (0 : V) ∈ S i)
    (hx : x ∈ space S s) (hno : ¬ reach S s x) :
    ∃ t ⊆ s, (∀ z ∈ space S t, reach S t z) ∧
      finrank (ZMod 2) (space S t) + (s \ t).card < finrank (ZMod 2) (space S s) := by
  obtain ⟨t, ht, least⟩ := exists_min_image s.powerset
    (fun w => finrank (ZMod 2) (space S w) + (s \ w).card) s.powerset_nonempty
  have hts := mem_powerset.mp ht
  have key : ∀ w ⊆ s, finrank (ZMod 2) (space S t) + (s \ t).card ≤
      finrank (ZMod 2) (space S w) + (s \ w).card :=
    fun w hw => least w (mem_powerset.mpr hw)
  refine ⟨t, hts, ?_, ?_⟩
  · apply exact_of_covers_bot
    apply cover_of_feasible S t ⊥ (fun i hi => hz i (hts hi))
    intro w hw
    rw [bot_sup_eq, bot_sup_eq]
    have g := hw.trans hts
    have h₁ := key w g
    have h₂ := card_sdiff_add_card_eq_card hts
    have h₃ := card_sdiff_add_card_eq_card g
    omega
  · by_contra h
    apply hno
    refine exact_of_covers_bot (cover_of_feasible S s ⊥ hz ?_) _ hx
    intro w hw
    rw [bot_sup_eq, bot_sup_eq]
    have a := key w hw
    have b := card_sdiff_add_card_eq_card hw
    omega

omit [FiniteDimensional (ZMod 2) V] in
lemma can_charge {k : ℕ} (hc : can S k s x) : x ∈ space S s := by
  cases k with
  | zero => simpa [can] using hc
  | succ n => rw [can] at hc; exact hc.1

/-- The weak fixed-row consequence of the adaptive game. For each prescribed
set of at most k rows there exists a set of replies leaving compatible charge.
There is no requirement of simultaneous choices for different row sets. -/
def plans (S : I → Finset V) (k : ℕ) (s : Finset I) (x : V) : Prop :=
  ∀ t ⊆ s, (s \ t).card ≤ k →
    ∃ y, reach S (s \ t) y ∧ x - y ∈ space S t

omit [FiniteDimensional (ZMod 2) V] in
theorem plans_of_can {k : ℕ} (hc : can S k s x) : plans S k s x := by
  intro t hts hcard
  induction k generalizing s x with
  | zero =>
    have he : s = t := (eq_of_subset_of_card_le hts (by
      have h := card_sdiff_add_card_eq_card hts
      omega)).symm
    subst t
    exact ⟨0, by simp [reach], by simpa using can_charge hc⟩
  | succ k ih =>
    by_cases ht : s = t
    · subst t
      exact ⟨0, by simp [reach], by simpa using can_charge hc⟩
    have hlt : t ⊂ s := ⟨hts, fun h => ht (Subset.antisymm h hts)⟩
    obtain ⟨i, hi, hit⟩ := (ssubset_iff_of_subset hts).mp hlt
    have hin : i ∈ s \ t := mem_sdiff.mpr ⟨hi,hit⟩
    have he : (s.erase i) \ t = (s \ t).erase i := by
      ext a
      simp only [mem_sdiff, mem_erase, and_assoc]
    rw [can] at hc
    obtain ⟨u,hu,hc'⟩ := hc.2 i hi
    have hts' := subset_erase.mpr ⟨hts, hit⟩
    have hcard' : ((s.erase i) \ t).card ≤ k := by
      rw [he]
      have h := card_erase_add_one hin
      omega
    obtain ⟨y,hy,hres⟩ := ih hc' hts' hcard'
    rw [he] at hy
    exact ⟨y + u, restore hin hy hu, by rwa [add_comm y u, sub_add_eq_sub_sub]⟩

omit [FiniteDimensional (ZMod 2) V] in
lemma plans_charge {k : ℕ} (hp : plans S k s x) : x ∈ space S s := by
  obtain ⟨y,hy,hres⟩ := hp s (Subset.refl _) (by simp)
  obtain ⟨f, _, he⟩ := hy
  simp at he
  rwa [← he, sub_zero] at hres

omit [FiniteDimensional (ZMod 2) V] in
lemma outside_cost {k : ℕ} (hp : plans S k s x) (hno : ¬ reach S s x)
    (ht : t ⊆ s) (hfull : ∀ z ∈ space S t, reach S t z) : k < (s \ t).card := by
  by_contra h
  obtain ⟨y,hy,hres⟩ := hp t ht (by omega)
  have h := combine sdiff_disjoint hy (hfull _ hres)
  rw [sdiff_union_of_subset ht, add_sub_cancel] at h
  exact hno h

omit [DecidableEq I] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] in
lemma on_special {i : I} (hz : ∀ j ∈ s, (0 : V) ∈ S j)
    (hi : i ∈ s) (hx : x ∈ S i) (hne : x ≠ 0) : i ∈ special S s :=
  mem_filter.mpr ⟨hi, one_lt_card.mpr ⟨x, hx, 0, hz i hi, hne⟩⟩

omit [FiniteDimensional (ZMod 2) V] in
lemma special_cost {k : ℕ} (hz : ∀ j ∈ s, (0 : V) ∈ S j) (hno : ¬ reach S s x)
    (hp : plans S k s x) : k < (special S s).card := by
  have hs : special S s ⊆ s := filter_subset _ _
  have hle : space S (s \ special S s) ≤ ⊥ := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨i, hi, hv⟩
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    by_cases h : v = 0
    · simp [h]
    · exact (h2 (on_special hz h1 hv h)).elim
  have h := outside_cost hp hno (sdiff_subset (s := s) (t := special S s)) (by
    intro v hv
    have he : v = 0 := by simpa using hle hv
    rw [he]
    exact zero_choice (fun _ hi => hz _ (sdiff_subset hi)))
  rwa [sdiff_sdiff_self_left, inter_eq_right.mpr hs] at h

/-- A signed response plan of depth k for an unattainable target needs
at least k+2 dimensions in the total span. -/
theorem budget {k : ℕ} (hz : ∀ j ∈ s, (0 : V) ∈ S j) (hno : ¬ reach S s x)
    (hp : plans S k s x) : k + 2 ≤ finrank (ZMod 2) (space S s) := by
  obtain ⟨t, ht, cover, cost⟩ := covered_core hz (plans_charge hp) hno
  have h := outside_cost hp hno ht cover
  omega

/-- At depth d−2 the span of the inside core must be zero. -/
theorem tight_core (hz : ∀ j ∈ s, (0 : V) ∈ S j) (hno : ¬ reach S s x)
    (hp : plans S (finrank (ZMod 2) V - 2) s x) :
    ∃ t ⊆ s, space S t = ⊥ ∧ (s \ t).card = finrank (ZMod 2) V - 1 := by
  obtain ⟨t, ht, cover, cost⟩ := covered_core hz (plans_charge hp) hno
  have h := outside_cost hp hno ht cover
  have b := Submodule.finrank_le (space S s)
  exact ⟨t, ht, Submodule.finrank_eq_zero.mp (by omega), by omega⟩

omit [FiniteDimensional (ZMod 2) V] in
lemma not_full {i : I} {k : ℕ} (hz : ∀ j ∈ s, (0 : V) ∈ S j) (hno : ¬ reach S s x)
    (hp : plans S k s x) (hl : (special S s).card ≤ k + 1) (hi : i ∈ special S s) :
    ∃ v ∈ Submodule.span (ZMod 2) (S i : Set V), v ∉ S i := by
  let p := (special S s).erase i
  have him : i ∈ s \ p := mem_sdiff.mpr ⟨(mem_filter.mp hi).1,notMem_erase _ _⟩
  have hle : space S (s \ p) ≤ Submodule.span (ZMod 2) (S i : Set V) := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨j, hj, hv⟩
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
    by_cases h : v = 0
    · simp [h]
    have hji : j = i := by
      by_contra hn
      exact h2 (mem_erase.mpr ⟨hn, on_special hz h1 hv h⟩)
    exact Submodule.subset_span (show v ∈ (S i : Set V) by subst j; exact hv)
  by_contra hm
  have h : k < (s \ (s \ p)).card := by
    apply outside_cost hp hno sdiff_subset
    intro v hv
    have hmem : v ∈ S i := by
      by_contra hn
      exact hm ⟨v, hle hv, hn⟩
    simpa using restore him (zero_choice (fun j hj => hz j (sdiff_subset (mem_of_mem_erase hj)))) hmem
  rw [sdiff_sdiff_self_left] at h
  have hsmall : (s ∩ p).card ≤ p.card := card_le_card inter_subset_right
  have hpiv : p.card + 1 = (special S s).card := card_erase_add_one hi
  omega

end Pivot

variable {I V : Type} [DecidableEq I] [AddCommGroup V] [Module (ZMod 2) V]
variable [FiniteDimensional (ZMod 2) V] {S : I → Finset V} {s : Finset I} {L : V}

/-- The rejection bound already holds for fixed-row response plans. -/
theorem not_plans_of_not_reach (hz : ∀ i ∈ s, (0 : V) ∈ S i) (hno : ¬ reach S s L) :
    ¬ Pivot.plans S (finrank (ZMod 2) V - 1) s L := by
  intro hp
  have h := Pivot.budget hz hno hp
  have b := Submodule.finrank_le (space S s)
  omega

/-- Theorem 2, first rejection depth at most d−1 in the row shadow game. -/
theorem not_can_of_not_reach (hz : ∀ i ∈ s, (0 : V) ∈ S i) (hno : ¬ reach S s L) :
    ¬ can S (finrank (ZMod 2) V - 1) s L :=
  fun hc => not_plans_of_not_reach hz hno (Pivot.plans_of_can hc)

/-- The nonsingleton count needs only the weaker fixed-row interface.
In particular the all-history proof may use any one legal history per pivot set. -/
theorem special_card_of_plans (hz : ∀ i ∈ s, (0 : V) ∈ S i) (hno : ¬ reach S s L)
    (hp : Pivot.plans S (finrank (ZMod 2) V - 2) s L) :
    (special S s).card = finrank (ZMod 2) V - 1 := by
  obtain ⟨t, ht, hbot, size⟩ := Pivot.tight_core hz hno hp
  have hs : special S s ⊆ s \ t := by
    intro i hi
    obtain ⟨hi,hcard⟩ := mem_filter.mp hi
    refine mem_sdiff.mpr ⟨hi, ?_⟩
    intro hit
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hcard
    have hx' := Pivot.enter hit hx
    have hy' := Pivot.enter hit hy
    rw [hbot] at hx' hy'
    simp only [Submodule.mem_bot] at hx' hy'
    exact hne (hx'.trans hy'.symm)
  have lower := Pivot.special_cost hz hno hp
  have upper := card_le_card hs
  omega

/-- Strategic acceptance at depth d−2 forces exactly d−1 nonsingletons. -/
theorem special_card_of_can (hz : ∀ i ∈ s, (0 : V) ∈ S i) (hno : ¬ reach S s L)
    (hc : can S (finrank (ZMod 2) V - 2) s L) :
    (special S s).card = finrank (ZMod 2) V - 1 :=
  special_card_of_plans hz hno (Pivot.plans_of_can hc)

/-- Strategic acceptance in the equality case forces the full ambient span. -/
theorem full_span_of_can (hz : ∀ i ∈ s, (0 : V) ∈ S i) (hno : ¬ reach S s L)
    (hc : can S (finrank (ZMod 2) V - 2) s L) : space S s = ⊤ := by
  apply Submodule.eq_of_le_of_finrank_eq le_top
  have h := Pivot.budget hz hno (Pivot.plans_of_can hc)
  have b := Submodule.finrank_le (space S s)
  rw [finrank_top]
  omega

/-- Every special row omits a vector in its own span. -/
theorem not_full_of_can (hz : ∀ i ∈ s, (0 : V) ∈ S i) (hno : ¬ reach S s L)
    (hc : can S (finrank (ZMod 2) V - 2) s L) {i : I} (hi : i ∈ special S s) :
    ∃ v ∈ Submodule.span (ZMod 2) (S i : Set V), v ∉ S i :=
  Pivot.not_full hz hno (Pivot.plans_of_can hc)
    (by rw [special_card_of_can hz hno hc]; omega) hi

end Primrose
