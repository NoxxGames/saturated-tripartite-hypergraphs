module

public import GameA
public import Theorem2
public import RealSpan

@[expose] public section

namespace Primrose
open Ten Finset

variable {I V : Type} [DecidableEq I] [AddCommGroup V]
  {a : I → V} {S : I → Finset V} {T : Finset I} {y z : I → V}

omit [DecidableEq I] in
lemma genIn {i : I} {b : V} (hi : i ∈ T) (hb : b ∈ S i) : b ∈ generated S T :=
  AddSubgroup.subset_closure (k:={x | ∃ j ∈ T, x ∈ S j}) ⟨_,hi,hb⟩

omit [DecidableEq I] in
lemma genMon {U : Finset I} (h : T ⊆ U) : generated S T ≤ generated S U := by
  apply (AddSubgroup.closure_le _).mpr
  rintro x ⟨i,hi,hx⟩
  exact genIn (h hi) hx

lemma canA_charge {n : ℕ} {L : V} (h : canA S n T L) : L ∈ generated S T := by
  cases n with
  | zero => exact h
  | succ n => rw [canA] at h;exact h.1

lemma no_all_special (hz : ∀ i ∈ T, 0 ∈ S i)
    {L : V} (hno : ¬reach S T L) : ¬canA S (special S T).card T L := by
  induction T using Finset.strongInductionOn generalizing L
  rename_i s ih
  ·
    intro yes
    by_cases he : (special S s).Nonempty
    · obtain ⟨i,hi⟩ := he
      have hm := (mem_filter.mp hi).1
      have eq : (special S s).card = (special S (s.erase i)).card+1 := by
        rw [special_erase,card_erase_add_one hi]
      rw [eq,canA] at yes
      obtain ⟨b,hb,hc⟩ := yes.2 i hm
      exact ih _ (erase_ssubset hm) (fun _ h => hz _ (mem_of_mem_erase h))
        (fun h => hno (put_back hm hb h)) hc
    · have sub : generated S s ≤ ⊥ := by
        apply (AddSubgroup.closure_le _).mpr
        rintro x ⟨i,hi,hx⟩
        exact AddSubgroup.mem_bot.mpr
          (non_special_eq_zero hz hi (fun t => he ⟨_,t⟩) hx)
      have eq := AddSubgroup.mem_bot.mp (sub (canA_charge yes))
      exact hno ⟨fun _ => 0,hz,by simp [eq]⟩

theorem full_of_few {k : ℕ} (hs : (special S T).card = k+1)
    (hg : ∀ i ∈ special S T, AddSubgroup.closure (S i : Set V) = ⊤)
    (U : Finset I) (h : U.card ≤ k) : generated S (T \ U) = ⊤ := by
  obtain ⟨i,hi,notin⟩ := exists_mem_notMem_of_card_lt_card (show U.card < (special S T).card by omega)
  have sub : AddSubgroup.closure (S i : Set V) ≤ generated S (T \ U) := by
    exact (AddSubgroup.closure_le _).mpr (fun _ hm => genIn (mem_sdiff.mpr ⟨(mem_filter.mp hi).1,notin⟩) hm)
  rw [hg _ hi] at sub
  exact top_unique sub

variable [Fintype I] [Fintype V] [DecidableEq V]

theorem rowA {n : ℕ} (hl : legal a S T y z) (bound : T.card + n ≤ Fintype.card I)
    (ht : test a S n T y z) : canA S n (univ \ T) (charge a T y z) := by
  induction n generalizing T y z with
  | zero =>
    rw [test] at ht
    exact signed_charge hl ht.1
  | succ n ih =>
    rw [test] at ht
    have replies : ∀ i ∈ univ \ T, ∃ u ∈ S i,
        canA S n ((univ \ T).erase i) (charge a T y z - u) := by
      intro i hi
      have hn := (mem_sdiff.mp hi).2
      obtain ⟨b,c,_,hb,hc,ha,ht'⟩ := ht.1 i hn
      refine ⟨offset a i b c,ha,?_⟩
      have h := ih (legal_step hl hn hb hc ha)
        (by rw [card_insert_of_notMem hn]; omega) ht'
      rw [charge_step hn] at h
      have e : univ \ insert i T = (univ \ T).erase i := by ext; simp
      rwa [e] at h
    rw [canA]
    refine ⟨?_,replies⟩
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ \ T).card by rw [card_univ_sdiff];omega)
    obtain ⟨u,hu,hs⟩ := replies i hi
    have h1 := genMon (erase_subset i (univ \ T)) (canA_charge hs)
    have h2 := (generated S (univ \ T)).add_mem h1 (genIn hi hu)
    rwa [sub_add_cancel] at h2

theorem from_history {k : ℕ} (card : Fintype.card I = Fintype.card V)
    (control : ∀ t ≤ k, allSigned a S t) (pos : positiveThrough a S k)
    {n : ℕ} (size : T.card+n ≤ k) (hleg : legal a S T y z) :
    test a S n T y z := by
  have frac := pos T (by omega) y z hleg
  have hf := weaken_fractional frac
  have h1 : (univ \ T).card = (univ \ T.image y).card := by
    rw [card_univ_sdiff,card_univ_sdiff,card,card_image_of_injOn hleg.1]
  have h2 : (univ \ T).card = (univ \ T.image z).card := by
    rw [card_univ_sdiff,card_univ_sdiff,card,card_image_of_injOn hleg.2.1]
  induction n generalizing T y z with
  | zero =>
    rw [test]
    exact ⟨control _ (by omega) _ rfl _ _ hleg,hf,fractional_pairTests h1 h2 hf⟩
  | succ n ih =>
    obtain ⟨w,supp,hr,hc,hs⟩ := hf
    have get {A B : Type} (U : Finset A) (W : Finset B) (v : A → B → ℚ)
        (total : (∑ a ∈ U,∑ b ∈ W, v a b) = 1) :
        ∃ a ∈ U, ∃ b ∈ W, v a b ≠ 0 := by
      by_contra! hn
      have zz : (∑ a ∈ U,∑ b ∈ W, v a b) = 0 :=
        sum_eq_zero fun a ha => sum_eq_zero fun b hb => hn a ha b hb
      simp [zz] at total
    have step (i : I) (hi : i ∈ univ \ T) (j : V) (hj : j ∈ univ \ T.image y)
        (l : V) (hl : l ∈ univ \ T.image z) (hw : w i j l ≠ 0) :
        i ∉ T ∧ j ∉ T.image y ∧ l ∉ T.image z ∧ member a S i j l ∧
          test a S n (insert i T) (Function.update y i j) (Function.update z i l) := by
      have ni := (mem_sdiff.mp hi).2
      have nj := (mem_sdiff.mp hj).2
      have nl := (mem_sdiff.mp hl).2
      have h := (supp i hi j hj l hl).2.1 hw
      refine ⟨ni,nj,nl,h,?_⟩
      have hh := legal_step hleg ni nj nl h
      have ht : (insert i T).card + n ≤ k := by rw [card_insert_of_notMem ni];omega
      have hfr := pos _ (by omega : (insert i T).card ≤ k) _ _ hh
      exact ih ht hh hfr (weaken_fractional hfr)
        (by rw [card_univ_sdiff,card_univ_sdiff,card,card_image_of_injOn hh.1])
        (by rw [card_univ_sdiff,card_univ_sdiff,card,card_image_of_injOn hh.2.1])
    rw [test]
    refine ⟨?_,?_,?_⟩
    · intro i hi
      have h := mem_sdiff.mpr ⟨mem_univ _,hi⟩
      obtain ⟨j,hj,l,hl,hw⟩ := get _ _ _ (hr i h)
      exact ⟨j,l,step i h j hj l hl hw⟩
    · intro j hj
      have h := mem_sdiff.mpr ⟨mem_univ _,hj⟩
      obtain ⟨i,hi,l,hl,hw⟩ := get _ _ (fun i l => w i j l) (hc j h)
      exact ⟨i,l,step i hi j h l hl hw⟩
    · intro l hl
      have h := mem_sdiff.mpr ⟨mem_univ _,hl⟩
      obtain ⟨i,hi,j,hj,hw⟩ := get _ _ (fun i j => w i j l) (hs l h)
      exact ⟨i,j,step i hi j hj l h hw⟩

end Primrose
