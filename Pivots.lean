module

public import Pair

@[expose] public section

/-! Passing from the global sumset problem to two neighbouring rows.
    The common residual in lemma8 is chosen before either of the last pivots. -/
namespace Primrose
open Finset
variable {I V : Type} [DecidableEq I] [AddCommGroup V]
variable {S : I → Finset V} {s : Finset I} {L : V} {i j : I}

theorem put_back (hi : i ∈ s) {a : V} (ha : a ∈ S i)
    (r : reach S (s.erase i) (L - a)) : reach S s L := by
  obtain ⟨f,hf,hs⟩ := r
  refine ⟨Function.update f i a, ?_, ?_⟩
  · intro j hj
    by_cases e : j = i
    · simpa [e] using ha
    rw [Function.update_of_ne e]
    exact hf _ (mem_erase.mpr ⟨e,hj⟩)
  · rw [sum_update_of_mem hi, sdiff_singleton_eq_erase, hs, add_sub_cancel]

/-- Each summand of each pair is non-extendible. This implication even works
    in an arbitrary abelian group. -/
theorem maxLeft_of_saturated (sat : saturated S s L)
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) : MaxLeft (S i) (S j) := by
  intro g cover
  by_contra hn
  obtain ⟨f,hf,hfL⟩ := sat.2 i hi g hn
  have hji := mem_erase.mpr ⟨ne.symm,hj⟩
  obtain ⟨a,ha,b,hb,h⟩ := cover (f j) (hf j hji)
  apply sat.1
  apply put_back hi ha
  apply put_back hji hb
  refine ⟨f,fun _ hm => hf _ (mem_of_mem_erase hm), ?_⟩
  have hf' := sum_erase_add _ f hji
  rw [hfL] at hf'
  rw [← sub_add_eq_sub_sub, ← h, sub_add_eq_sub_sub]
  exact eq_sub_of_add_eq hf'

variable [Module (ZMod 2) V]

omit [AddCommGroup V] [Module (ZMod 2) V] in
theorem special_erase (i : I) : special S (s.erase i) = (special S s).erase i := by
  simp only [special, filter_erase]

omit [DecidableEq I] [Module (ZMod 2) V] in
theorem non_special_eq_zero (zero : ∀ k ∈ s, 0 ∈ S k) (hi : i ∈ s)
    (hn : i ∉ special S s) {a : V} (ha : a ∈ S i) : a = 0 := by
  have h : (S i).card ≤ 1 := by
    by_contra! hc
    exact hn (mem_filter.mpr ⟨hi,hc⟩)
  exact card_le_one.mp h a ha _ (zero _ hi)

theorem one_space (zero : ∀ k ∈ s, 0 ∈ S k) (only : ∀ k ∈ special S s, k = i) :
    space S s ≤ lin (S i) := by
  apply Submodule.span_le.mpr
  rintro x ⟨k,hk,hx⟩
  by_cases h : k ∈ special S s
  · rw [← only k h]
    exact Submodule.subset_span hx
  · rw [non_special_eq_zero zero hk h hx]
    exact (lin _).zero_mem

omit [Module (ZMod 2) V] in
theorem only_reach (zero : ∀ k ∈ s, 0 ∈ S k) (hi : i ∈ s)
    (ha : L ∈ S i) : reach S s L := by
  apply put_back hi ha
  refine ⟨fun _ => 0,fun _ h => zero _ (mem_of_mem_erase h),by simp⟩

/-- Stop the game precisely when only a specified set of nonsingletons survives.
    No order or future moves appear in the premise of the existential. -/
theorem stop_at {k n : ℕ} {T : Finset I} (ht : T ⊆ special S s)
    (cnt : (special S s).card = T.card + k)
    (no : ¬ reach S s L) (pass : can S (n+k) s L) :
    ∃ r : Finset I, ∃ z : V, r ⊆ s ∧ special S r = T ∧ ¬reach S r z ∧ can S n r z := by
  induction k generalizing s L with
  | zero =>
    exact ⟨s,L,Subset.refl s,(eq_of_subset_of_card_le ht (by omega)).symm,no,pass⟩
  | succ k ih =>
    obtain ⟨u,hu,hut⟩ := exists_mem_notMem_of_card_lt_card (show T.card < (special S s).card by omega)
    have hus := (mem_filter.mp hu).1
    rw [Nat.add_succ, can] at pass
    obtain ⟨a,ha,hp⟩ := pass.2 u hus
    have hsub : T ⊆ special S (s.erase u) := by
      rw [special_erase]
      exact fun b h => mem_erase.mpr ⟨by rintro rfl; exact hut h, ht h⟩
    have hcnt : (special S (s.erase u)).card = T.card+k := by
      rw [special_erase,card_erase_of_mem hu]; omega
    obtain ⟨r,z,h1,h2,h3,h4⟩ := ih hsub hcnt (fun h => no (put_back hus ha h)) hp
    exact ⟨r,z,h1.trans (erase_subset _ _),h2,h3,h4⟩

theorem last_gap (zero : ∀ k ∈ s, 0 ∈ S k)
    (no : ¬ reach S s L) (pass : can S ((special S s).card - 1) s L)
    (hi : i ∈ special S s) : ∃ x ∈ lin (S i), x ∉ S i := by
  have pos := card_pos.mpr (show (special S s).Nonempty from ⟨i,hi⟩)
  obtain ⟨r,z,hsub,hr,hn,hp⟩ := stop_at (n := 0) (k := (special S s).card - 1)
    (singleton_subset_iff.mpr hi) (by rw [card_singleton]; omega) no (by simpa)
  rw [can] at hp
  have zz : ∀ k ∈ r, 0 ∈ S k := fun _ h => zero _ (hsub h)
  have hri : i ∈ r := (mem_filter.mp (show i ∈ special S r by simp [hr])).1
  refine ⟨z,one_space zz (by simp [hr]) hp,fun h => hn (only_reach zz hri h)⟩

/-- The two last pivots of Lemma 8, for any number of singleton rows. -/
theorem lemma8 (zero : ∀ k ∈ s, 0 ∈ S k)
    (no : ¬ reach S s L) (pass : can S ((special S s).card - 1) s L)
    (hi : i ∈ special S s) (hj : j ∈ special S s) (ne : i ≠ j) :
    ∃ x : V, x ≠ 0 ∧ x ∈ lin (S i) ∧ x ∈ lin (S j) := by
  have hpair : ({i,j} : Finset I) ⊆ special S s := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  have pos := card_le_card hpair
  rw [card_pair ne] at pos
  obtain ⟨r,z,hsub,hr,hn,hp⟩ := stop_at (n := 1) (k := (special S s).card - 2)
    hpair (by rw [card_pair ne]; omega) no (by rwa [show 1+((special S s).card-2) = (special S s).card-1 by omega])
  have zz : ∀ k ∈ r, 0 ∈ S k := fun _ h => zero _ (hsub h)
  have hir : i ∈ r := (mem_filter.mp (show i ∈ special S r by simp [hr])).1
  have hjr : j ∈ r := (mem_filter.mp (show j ∈ special S r by simp [hr])).1
  rw [can] at hp
  obtain ⟨a,ha,hza⟩ := hp.2 i hir
  obtain ⟨b,hb,hzb⟩ := hp.2 j hjr
  rw [can,ZModModule.sub_eq_add] at hza hzb
  have hi' : z+b ∈ lin (S i) := by
    refine one_space (s := r.erase j) (fun _ h => zz _ (mem_of_mem_erase h)) ?_ hzb
    simp [special_erase,hr]
    exact fun k hk h => h.resolve_right hk
  have hj' : z+a ∈ lin (S j) := by
    refine one_space (s := r.erase i) (fun _ h => zz _ (mem_of_mem_erase h)) ?_ hza
    simp [special_erase,hr]
  refine ⟨z+a+b,?_,?_,(lin _).add_mem hj' (Submodule.subset_span hb)⟩
  · intro he
    have hval := binary_eq_zero he
    apply hn
    apply put_back hir ha
    rw [ZModModule.sub_eq_add,hval]
    exact only_reach (fun _ h => zz _ (mem_of_mem_erase h)) (mem_erase.mpr ⟨ne.symm,hjr⟩) hb
  · rw [add_right_comm]
    exact (lin _).add_mem hi' (Submodule.subset_span ha)

/-- Directly reusable version before invoking the independent-row bound. -/
theorem lemma9_rows (zero : ∀ k ∈ s, 0 ∈ S k)
    (sat : saturated S s L) (pass : can S ((special S s).card - 1) s L)
    (hi : i ∈ special S s) (hj : j ∈ special S s) (ne : i ≠ j)
    (h3 : (S i).card = 3) : 5 ≤ (S j).card :=
  have ai := (mem_filter.mp hi).1
  have bj := (mem_filter.mp hj).1
  lemma9_pair (zero _ ai) (zero _ bj) h3 (maxLeft_of_saturated sat ai bj ne)
    (maxLeft_of_saturated sat bj ai ne.symm) (lemma8 zero sat.1 pass hi hj ne)

end Primrose
