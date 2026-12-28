module

public import ClapPins

@[expose] public section

/-! Enough actual surviving neutral options for a negative unary pin. -/

namespace Primrose.Clap
open Finset
variable {I G : Type} [DecidableEq I] [Fintype I] [AddCommGroup G]
variable [Fintype G] [DecidableEq G]
variable {p n : ℕ} {a c w : I → G} {S : I → Finset G}

/- Each missing physical position removes at most one distinct representative
from a predetermined injection on all except p physical indices. -/
omit [AddCommGroup G] [Fintype G] in
lemma support_bound {f : I → G} (hc : Host.copies f p) (T : Finset I) :
    Fintype.card I ≤ ((univ \ T).image f).card + T.card + p := by
  obtain ⟨B,hb,hinj⟩ := hc.2
  have sub : univ \ (B ∪ T) ⊆ univ \ B := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hi).2 (mem_union_left _ h)⟩
  have keep : univ \ (B ∪ T) ⊆ univ \ T := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hi).2 (mem_union_right _ h)⟩
  have cmp := card_le_card (image_subset_image (f:=f) keep)
  rw [card_image_of_injOn (hinj.mono (coe_subset.mpr sub)),card_univ_sdiff] at cmp
  have := card_union_le B T
  omega

/-- At least m−2r distinct neutral displacement contacts remain, where
m is the unpadded group size. The map below indexes contacts by symbols. -/
theorem contact_count (hc : Host.copies c p) (hw : Host.copies w p)
    (hsize : Fintype.card G + p ≤ Fintype.card I)
    (x : G) (T : Finset I) (y z : I → I) :
    Fintype.card G - 2*T.card ≤
    ((((univ \ T.image y).image c).image (fun v => x+v)) ∩
     ((univ \ T.image z).image w)).card := by
  let A := ((univ \ T.image y).image c).image (fun v => x+v)
  let B := (univ \ T.image z).image w
  have hA : Fintype.card G ≤ A.card+T.card := by
    have h₀ := support_bound hc (T.image y)
    have h₁ : (T.image y).card ≤ T.card := card_image_le
    unfold A
    rw [card_image_of_injective _ (fun _ _ he => add_left_cancel he)]
    omega
  have hB : Fintype.card G ≤ B.card+T.card := by
    have h₀ := support_bound hw (T.image z)
    have h₁ : (T.image z).card ≤ T.card := card_image_le
    unfold B;omega
  have h := card_union_add_card_inter A B
  have h' := card_le_univ (A ∪ B)
  change _ ≤ (A ∩ B).card
  omega

theorem contacts (hz : ∀ i, 0 ∈ S i) (hc : Host.copies c p) (hw : Host.copies w p)
    (hsize : Fintype.card G + p ≤ Fintype.card I) (hk : 2*n ≤ Fintype.card G) :
    two (Host.chart a c w S) n := by
  intro T ht y z _ i _ j k
  have enough := contact_count hc hw hsize (a i) T y z
  obtain ⟨u,hu,hne⟩ := exists_mem_ne (lt_of_lt_of_le (by omega : 1 < Fintype.card G-2*T.card)
    enough) (w k)
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hu
  obtain ⟨x,hx,he⟩ := mem_image.mp h₁
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h₂
  refine ⟨s,t,(mem_sdiff.mp hs).2,(mem_sdiff.mp ht).2,?_,?_⟩
  · unfold Host.chart
    rw [← he,add_sub_cancel_right,sub_self]
    exact hz i
  · exact fun eq => hne (congrArg w (congrArg Prod.snd eq))

theorem padded_pins (hz : ∀ i, 0 ∈ S i) (hc : Host.copies c p) (hw : Host.copies w p)
    (hsize : Fintype.card G + p ≤ Fintype.card I) (hk : 2*n ≤ Fintype.card G)
    (h : Host.certs (Host.chart a c w S) n) :
    all_pins (Host.chart a c w S) n :=
  pin_every_assignment h (contacts hz hc hw hsize hk)

omit [AddCommGroup G] in
lemma id_copies (G : Type) [Fintype G] [DecidableEq G] : Host.copies (id : G → G) 0 := by
  constructor
  · intro g
    apply le_trans _ (card_le_two (a:=g) (b:=g))
    exact card_le_card (by intro i hi;simpa [(mem_filter.mp hi).2] using (mem_filter.mp hi).2)
  · exact ⟨∅,by simp,Function.injective_id.injOn⟩

theorem ordinary_pins {a : G → G} {S : G → Finset G}
    (hz : ∀ i, 0 ∈ S i) (hk : 2*n ≤ Fintype.card G)
    (pos : positiveThrough a S n) (allS : everySigned a S n) :
    all_pins (Host.chart a id id S) n :=
  padded_pins hz (id_copies G) (id_copies G) (by simp) hk (Host.unpadded pos allS)

end Primrose.Clap
