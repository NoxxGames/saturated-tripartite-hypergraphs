module

public import PruneTable

@[expose] public section

namespace Primrose.Pruning
open Finset Ten

variable {r : ℕ} {g : T r}

lemma margin_full {V : Type} [Fintype V] [DecidableEq V]
    (T₁ T₂ T₃ : Finset V) (w : V → V → V → ℤ)
    (hw : ∀ x y z, w x y z ≠ 0 → x ∉ T₁ ∧ y ∉ T₂ ∧ z ∉ T₃)
    (hs : ∀ x ∈ univ \ T₁, (∑ y ∈ univ \ T₂, ∑ z ∈ univ \ T₃, w x y z) = 1) (x : V) :
    (∑ y, ∑ z, w x y z) = if x ∈ T₁ then 0 else 1 := by
  split
  next h =>
    exact sum_eq_zero fun y _ => sum_eq_zero fun z _ => by
      by_contra hn; exact (hw x y z hn).1 h
  next h =>
    rw [← hs x (mem_sdiff.mpr ⟨mem_univ _,h⟩)]
    have sub (y : V) : ∑ z ∈ univ \ T₃, w x y z = ∑ z, w x y z :=
      sum_subset (subset_univ _) fun z hz hn => by
        by_contra ne
        exact hn (mem_sdiff.mpr ⟨hz,(hw x y z ne).2.2⟩)
    simp only [sub]
    symm
    exact sum_subset (subset_univ _) fun y hy hn => sum_eq_zero fun z _ => by
      by_contra ne
      exact hn (mem_sdiff.mpr ⟨hy,(hw x y z ne).2.1⟩)

abbrev ArrayZ (r : ℕ) := Label r → Label r → Label r → ℤ

def SignedArray (g : T r) (w : ArrayZ r) : Prop :=
    (∀ x y z, w x y z ≠ 0 →
      x ∉ pins r ∧ y ∉ (pins r).image takeY ∧ z ∉ (pins r).image takeZ ∧ kept g x y z) ∧
    (∀ x, (∑ y, ∑ z, w x y z) = if x ∈ pins r then 0 else 1) ∧
    (∀ y, (∑ x, ∑ z, w x y z) = if y ∈ (pins r).image takeY then 0 else 1) ∧
    (∀ z, (∑ x, ∑ y, w x y z) = if z ∈ (pins r).image takeZ then 0 else 1)

lemma signed_array_iff (g : T r) :
    Host.signed (kept g) (pins r) takeY takeZ ↔ ∃ w, SignedArray g w := Iff.rfl

lemma table_signed_array (hr : 0 < r) {w : Edge r → ℤ} (hw : UnitMargins (edge g) w) :
    SignedArray g (table g w) := by
  obtain ⟨hx,hy,hz⟩ := table_sums hr hw
  have live (x y z : Label r) (h : table g w x y z ≠ 0) :
      x ∉ pins r ∧ y ∉ (pins r).image takeY ∧ z ∉ (pins r).image takeZ ∧ kept g x y z := by
    obtain ⟨a,b,c,d⟩ := table_support hr g w x y z h
    exact ⟨(mem_sdiff.mp a).2,(mem_sdiff.mp b).2,(mem_sdiff.mp c).2,d⟩
  refine ⟨live,margin_full _ _ _ _ ?_ hx,?_,?_⟩
  · exact fun x y z h => ⟨(live x y z h).1,(live x y z h).2.1,(live x y z h).2.2.1⟩
  · apply margin_full _ _ _ (fun y x z => table g w x y z) _ hy
    exact fun y x z h => ⟨(live x y z h).2.1,(live x y z h).1,(live x y z h).2.2.1⟩
  · apply margin_full _ _ _ (fun z x y => table g w x y z) _ hz
    exact fun z x y h => ⟨(live x y z h).2.2.1,(live x y z h).1,(live x y z h).2.1⟩

lemma signed_table (hr : 0 < r) (hg : Valid g) :
    Host.signed (kept g) (pins r) takeY takeZ := by
  obtain ⟨w,hw,_⟩ := mass_attained hr hg
  exact ⟨_,table_signed_array hr hw⟩

lemma pass_zero (hr : 0 < r) (hg : Valid g) : Host.test (kept g) 0 (pins r) takeY takeZ := by
  obtain ⟨w,hw,hx,hy,hz⟩ := strict_table hr hg
  have hxy : (rows r).card = (cols r).card := by
    unfold rows cols
    rw [card_univ_sdiff,card_univ_sdiff,card_image_of_injOn (pin_legal hr hg).1]
  have hxz : (rows r).card = (syms r).card := by
    unfold rows syms
    rw [card_univ_sdiff,card_univ_sdiff,card_image_of_injOn (pin_legal hr hg).2.1]
  rw [Host.test]
  refine ⟨signed_table hr hg,⟨w,?_,hx,hy,hz⟩,?_,?_,?_⟩
  · exact fun i hi j hj k hk => ⟨(hw i hi j hj k hk).1,(hw i hi j hj k hk).2.1,by simp⟩
  · exact shadow hxy w (fun i hi j hj k hk =>
      ⟨(hw i hi j hj k hk).1,(hw i hi j hj k hk).2.1⟩) hx hy
  · apply shadow hxz (fun i k j => w i j k) _ _ hz
    · exact fun i hi k hk j hj => ⟨(hw i hi j hj k hk).1,(hw i hi j hj k hk).2.1⟩
    · intro i hi; rw [sum_comm]; exact hx i hi
  · apply shadow (hxy.symm.trans hxz) (fun j k i => w i j k)
    · exact fun j hj k hk i hi => ⟨(hw i hi j hj k hk).1,(hw i hi j hj k hk).2.1⟩
    · intro j hj; rw [sum_comm]; exact hy j hj
    · intro k hk; rw [sum_comm]; exact hz k hk

lemma forget_signed {P : Finset (Label r)} {y z : Label r → Label r}
    (h : Host.signed (kept g) P y z) : signed (base g) (allow g) P y z := by
  obtain ⟨w,hw,he⟩ := h
  refine ⟨w,?_,he⟩
  intro i j k hn
  obtain ⟨hi,hj,hk,hm,_⟩ := hw i j k hn
  exact ⟨hi,hj,hk,hm⟩

lemma no_reply (hr : 0 < r) (hg : Valid g) {y z : Label r}
    (hy : y ∉ (pins r).image takeY) (hz : z ∉ (pins r).image takeZ)
    (he : kept g (-u r) y z) :
    ¬ Host.signed (kept g) (insert (-u r) (pins r))
      (Function.update takeY (-u r) y) (Function.update takeZ (-u r) z) := by
  intro hs
  have h := legal_step (pin_legal hr hg) (B_live hr) hy hz he.1
  have hc := signed_charge h (forget_signed hs)
  have bot : generated (allow g) (univ \ insert (-u r) (pins r)) ≤ ⊥ := by
    rw [generated,AddSubgroup.closure_le]
    rintro a ⟨x,hx,ha⟩
    have hne := (mem_sdiff.mp hx).2
    have h₁ : x ≠ u r := by rintro rfl; exact hne (mem_insert_of_mem (A_used hr))
    have h₂ : x ≠ -u r := fun e => hne (mem_insert.mpr (.inl e))
    simpa [allow,h₁,h₂] using ha
  have hzero := AddSubgroup.mem_bot.mp (bot hc)
  change charge _ _ _ _ = 0 at hzero
  have hn : (∑ x ∈ pins r, offset (base g) x (takeY x) (takeZ x)) = 0 :=
    sum_eq_zero (pin_neutral g)
  rw [charge_step (B_live hr),charge,target_base,hn,sub_zero,sub_eq_zero] at hzero
  have ht : offset (base g) (-u r) y z ∈ allow g (-u r) := he.1
  rw [← hzero,at_B hr,small_mem] at ht
  exact ht.elim (fun e => (miss hr hg).1 (congrArg Prod.snd e))
    (fun e => (miss hr hg).2 (congrArg Prod.snd e))

theorem depth_one (hr : 0 < r) (hg : Valid g) :
    Host.test (kept g) 0 (pins r) takeY takeZ ∧ ¬ Host.test (kept g) 1 (pins r) takeY takeZ := by
  refine ⟨pass_zero hr hg,?_⟩
  rw [Host.test]
  intro h
  obtain ⟨y,z,_,hy,hz,he,ht⟩ := h.1 _ (B_live hr)
  rw [Host.test] at ht
  exact no_reply hr hg hy hz he ht.1

lemma residual_feasible (hr : 0 < r) (hg : Valid g) :
    signed (base g) (allow g) (pins r) takeY takeZ ∧
    fractional false (base g) (allow g) (rows r) (cols r) (syms r) := by
  obtain ⟨w,h,he⟩ := strict_table hr hg
  refine ⟨forget_signed (signed_table hr hg),w,?_,he⟩
  exact fun x hx y hy z hz => ⟨(h x hx y hy z hz).1,
    fun hn => ((h x hx y hy z hz).2.1 hn).1,by simp⟩


end Primrose.Pruning
