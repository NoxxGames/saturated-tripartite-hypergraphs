module

public import PaddedSigned
public import General
public import Shadow
public import HostCharge
public import RowGame

@[expose] public section

/-!
# Acceptance, rejection and identity-coordinate transfer on general hosts

Every level of the physical game is played on names. No injectivity on
the underlying group labels is required. Only the rejection argument
uses labels or the row-only subgroup game.
-/

namespace Primrose.Host

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]
variable {H : I → I → I → Prop} {T : Finset I} {y z : I → I}
variable {i j l : I} {k n : ℕ}

omit [Fintype I] in
lemma step (hl : legal H T y z) (hi : i ∉ T) (hj : j ∉ T.image y)
    (hk : l ∉ T.image z) (he : H i j l) :
    legal H (insert i T) (Function.update y i j) (Function.update z i l) := by
  refine ⟨Displacement.extend _ _ _ hl.1 (fun a ha e => hj (mem_image.mpr ⟨a,ha,e⟩)),
    Displacement.extend _ _ _ hl.2.1 (fun a ha e => hk (mem_image.mpr ⟨a,ha,e⟩)),?_⟩
  intro x hx
  rcases mem_insert.mp hx with heq | ht
  · subst x
    rwa [Function.update_self, Function.update_self]
  · have ne : x ≠ i := fun heq => hi (heq ▸ ht)
    rw [Function.update_of_ne ne,Function.update_of_ne ne]
    exact hl.2.2 _ ht

omit [Fintype I] [DecidableEq I] in
lemma weaker {X Y Z : Finset I} (hf : fractional true H X Y Z) :
    fractional false H X Y Z := by
  obtain ⟨w,h,h'⟩ := hf
  refine ⟨w,?_,h'⟩
  intro i hi j hj l hl
  have := h i hi j hj l hl
  exact ⟨this.1,this.2.1,by simp⟩

omit [Fintype I] [DecidableEq I] in
lemma shadows {X Y Z : Finset I} (hy : X.card = Y.card) (hz : X.card = Z.card)
    (hf : fractional false H X Y Z) : pairTests H X Y Z := by
  obtain ⟨w,h,hr,hc,hs⟩ := hf
  refine ⟨?_,?_,?_⟩
  · apply Ten.shadow hy w _ hr hc
    exact fun i hi j hj l hl => ⟨(h i hi j hj l hl).1,(h i hi j hj l hl).2.1⟩
  · apply Ten.shadow hz (fun i l j => w i j l) _ _ hs
    · exact fun i hi l hl j hj => ⟨(h i hi j hj l hl).1,(h i hi j hj l hl).2.1⟩
    · intro i hi;rw [sum_comm];exact hr _ hi
  · apply Ten.shadow (hy.symm.trans hz) (fun j l i => w i j l)
    · exact fun j hj l hl i hi => ⟨(h i hi j hj l hl).1,(h i hi j hj l hl).2.1⟩
    · intro j hj;rw [sum_comm];exact hc _ hj
    · intro l hl;rw [sum_comm];exact hs _ hl

omit [Fintype I] [DecidableEq I] in
lemma live_entry (X Y : Finset I) (w : I → I → ℚ)
    (h : (∑ i ∈ X,∑ j ∈ Y, w i j) = 1) :
    ∃ i ∈ X, ∃ j ∈ Y, w i j ≠ 0 := by
  by_contra! hn
  have hz : (∑ i ∈ X,∑ j ∈ Y,w i j) = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj => hn i hi j hj
  exact zero_ne_one (hz.symm.trans h)

/-- From any legal initial history, all remaining vertices have a valid reply
and the new history stays within the length certified by hh. -/
theorem pass_after (hh : certs H k) (hl : legal H T y z) (bound : T.card+n ≤ k) :
    test H n T y z := by
  induction n generalizing T y z with
  | zero =>
    obtain ⟨signedT,fracT⟩ := hh T (by omega) y z hl
    have hf := weaker fracT
    rw [test]
    exact ⟨signedT,hf,shadows
      (by rw [card_univ_sdiff,card_univ_sdiff,card_image_of_injOn hl.1])
      (by rw [card_univ_sdiff,card_univ_sdiff,card_image_of_injOn hl.2.1]) hf⟩
  | succ n ih =>
    obtain ⟨w,supp,hr,hc,hs⟩ := (hh T (by omega) y z hl).2
    have reply (i : I) (hi : i ∈ univ \ T) (j : I) (hj : j ∈ univ \ T.image y)
        (l : I) (hk : l ∈ univ \ T.image z) (hw : w i j l ≠ 0) :
        i ∉ T ∧ j ∉ T.image y ∧ l ∉ T.image z ∧ H i j l ∧
          test H n (insert i T) (Function.update y i j) (Function.update z i l) := by
      have ni := (mem_sdiff.mp hi).2
      have nj := (mem_sdiff.mp hj).2
      have nk := (mem_sdiff.mp hk).2
      have hv := (supp i hi j hj l hk).2.1 hw
      exact ⟨ni,nj,nk,hv,ih (step hl ni nj nk hv) (by rw [card_insert_of_notMem ni];omega)⟩
    rw [test]
    refine ⟨?_,?_,?_⟩
    · intro i hi
      have h := mem_sdiff.mpr ⟨mem_univ _,hi⟩
      obtain ⟨j,hj,l,hk,hw⟩ := live_entry _ _ _ (hr i h)
      exact ⟨j,l,reply i h j hj l hk hw⟩
    · intro j hj
      have h := mem_sdiff.mpr ⟨mem_univ _,hj⟩
      obtain ⟨i,hi,l,hk,hw⟩ := live_entry _ _ (fun i l => w i j l) (hc j h)
      exact ⟨i,l,reply i hi j h l hk hw⟩
    · intro l hk
      have h := mem_sdiff.mpr ⟨mem_univ _,hk⟩
      obtain ⟨i,hi,j,hj,hw⟩ := live_entry _ _ (fun i j => w i j l) (hs l h)
      exact ⟨i,j,reply i hi j hj l h hw⟩

section Charge

variable {G : Type} [AddCommGroup G] {a c w : I → G} {S : I → Finset G}

omit [Fintype I] in
lemma chosen_step (hi : i ∉ T) (j l : I) :
    (∑ v ∈ insert i T, (w (Function.update z i l v) - c (Function.update y i j v) - a v)) =
      (w l - c j - a i) + ∑ v ∈ T, (w (z v) - c (y v) - a v) := by
  rw [sum_insert hi, Function.update_self,Function.update_self]
  apply congrArg ((w l-c j-a i) + ·)
  refine sum_congr rfl fun v hv => ?_
  have ne : v ≠ i := fun he => hi (he ▸ hv)
  rw [Function.update_of_ne ne,Function.update_of_ne ne]

/-- The necessary row plan for arbitrary physical names, also with
repeated labels. The only size requirement prevents a vacuous pivot. -/
theorem shadow_rows (hl : legal (chart a c w S) T y z)
    (bound : T.card+n ≤ Fintype.card I) (ht : test (chart a c w S) n T y z) :
    canA S n (univ \ T) (charge a c w - ∑ i ∈ T, (w (z i)-c (y i)-a i)) := by
  induction n generalizing T y z with
  | zero =>
    rw [test] at ht
    exact padded_necessary hl ht.1
  | succ n ih =>
    rw [test] at ht
    let L := charge a c w - ∑ i ∈ T, (w (z i)-c (y i)-a i)
    have replies : ∀ i ∈ univ \ T, ∃ u ∈ S i, canA S n ((univ \ T).erase i) (L-u) := by
      intro r hr
      have hi := (mem_sdiff.mp hr).2
      obtain ⟨j,l,_,hj,hk,he,ht'⟩ := ht.1 r hi
      have h := ih (step hl hi hj hk he) (by rw [card_insert_of_notMem hi];omega) ht'
      rw [chosen_step hi j l,add_comm (w l - c j - a r),sub_add_eq_sub_sub] at h
      refine ⟨w l-c j-a r,he,?_⟩
      have e : univ \ insert r T = (univ \ T).erase r := by ext; simp
      rwa [e] at h
    rw [canA]
    refine ⟨?_,replies⟩
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (univ \ T).card by rw [card_univ_sdiff];omega)
    obtain ⟨u,hu,hs⟩ := replies r hr
    have h₁ := genMon (erase_subset r (univ \ T)) (canA_charge hs)
    have h₂ := (Ten.generated S (univ \ T)).add_mem h₁ (genIn hr hu)
    rwa [sub_add_cancel] at h₂

theorem depth_of_certs (hs : k+1 ≤ Fintype.card I)
    (hh : certs (chart a c w S) k)
    (bad : ¬ canA S (k+1) univ (charge a c w)) :
    (∀ j ≤ k, passes (chart a c w S) j) ∧ ¬ passes (chart a c w S) (k+1) := by
  have hl : legal (chart a c w S) ∅ id id := by simp [legal]
  constructor
  · exact fun _ h => pass_after hh hl (by simpa)
  · intro h
    apply bad
    simpa only [sdiff_empty, sum_empty, sub_zero] using
      shadow_rows (n:=k+1) hl (by simpa) h

end Charge

section Ordinary
variable {a : I → I} {S : I → Finset I} [AddCommGroup I]

theorem unpadded (pos : positiveThrough a S k) (allS : everySigned a S k) :
    certs (chart a id id S) k := by
  intro T ht y z hl
  exact ⟨allS T.card ht T rfl y z hl,pos T ht y z hl⟩

omit [Fintype I] [DecidableEq I] in
theorem ordinary_sat (hs : Ten.physicalSaturated a S) :
    sat (chart a id id S) := hs

omit [Fintype I] [DecidableEq I] in
theorem ordinary_complete (hc : completePairs a S) :
    complete (chart a id id S) := hc

theorem ordinary_edges (a : I → I) (S : I → Finset I) :
    edges (chart a id id S) = Ten.edges a S := by
  classical
  ext e
  rw [edges,Ten.edges,Finset.mem_filter,Finset.mem_filter]
  rfl

omit [DecidableEq I] in
theorem ordinary_charge (a : I → I) : charge a id id = Ten.target a := by
  rw [charge,Ten.target,sub_self,zero_sub]

theorem ordinary_passes (n : ℕ) :
    passes (chart a id id S) n ↔ accepts a S n := by
  have ht (j : ℕ) (T : Finset I) (y z : I → I) :
      test (chart a id id S) j T y z ↔ Primrose.test a S j T y z := by
    induction j generalizing T y z with
    | zero => rw [test, Primrose.test];rfl
    | succ j ih => simp only [test,Primrose.test,ih,chart,member,Ten.offset,id_eq]
  -- Both initial histories are empty. The recorded values outside them
  -- can always be discarded. The elementary game bridge below avoids
  -- making any equivariance assumption on a choice of future responses.
  have emptyAux {T : Finset I} {y z y' z' : I → I}
      (h : Set.EqOn y y' ↑T) (g : Set.EqOn z z' ↑T) (j : ℕ) :
      Primrose.test a S j T y z ↔ Primrose.test a S j T y' z' := by
    induction j generalizing T y z y' z' with
    | zero =>
      have hy : T.image y = T.image y' := image_congr h
      have hz : T.image z = T.image z' := image_congr g
      simp only [Primrose.test, basic,Ten.signed,hy,hz]
    | succ n ih =>
      have hy : T.image y = T.image y' := image_congr h
      have hz : T.image z = T.image z' := image_congr g
      have next (u v : I → I) (hh : Set.EqOn u v ↑T) (i x : I) :
          Set.EqOn (Function.update u i x) (Function.update v i x) ↑(insert i T) := by
        intro l hl
        rcases mem_insert.mp hl with he | hl
        · subst l;rw [Function.update_self,Function.update_self]
        · by_cases e : l=i
          · subst l; rw [Function.update_self,Function.update_self]
          rw [Function.update_of_ne e,Function.update_of_ne e,hh hl]
      rw [Primrose.test,Primrose.test]
      simp only [hy,hz]
      apply and_congr
      · apply forall_congr'; intro i
        apply forall_congr';intro _
        apply exists_congr;intro j
        apply exists_congr;intro l
        exact and_congr_right fun _ => and_congr_right fun _ =>
          and_congr_right fun _ => and_congr_right fun _ =>
          ih (next y y' h i j) (next z z' g i l)
      apply and_congr
      · apply forall_congr';intro i
        apply forall_congr';intro _
        apply exists_congr;intro j
        apply exists_congr;intro l
        exact and_congr_right fun _ => and_congr_right fun _ =>
          and_congr_right fun _ => and_congr_right fun _ =>
          ih (next y y' h j i) (next z z' g j l)
      · apply forall_congr';intro j
        apply forall_congr';intro _
        apply exists_congr;intro i
        apply exists_congr;intro l
        exact and_congr_right fun _ => and_congr_right fun _ =>
          and_congr_right fun _ => and_congr_right fun _ =>
          ih (next y y' h i l) (next z z' g i j)
  exact (ht n ∅ id id).trans (emptyAux (by simp) (by simp) n)

end Ordinary
end Primrose.Host
