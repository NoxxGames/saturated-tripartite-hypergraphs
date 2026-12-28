module

public import RowTransport
public import PureSigned

@[expose] public section

/-! On an undamaged board there is no hypothesis on baseline labels.
Even when the presentation has other free directions, the unit evaluates
to zero exactly when the ordinary charge belongs to the allowed subgroup. -/
namespace Primrose.SignedPart
open Finset Ten

variable {I V W : Type} [AddCommGroup V] [AddCommGroup W]
  {a : I → V} {S : I → Finset V} {f : I → W} {g h : V → W}
  {R : I → V → V → Prop} {u : ℕ}

/-- The period subgroup of a function need not be the entire group. -/
def periods (h : V → W) : AddSubgroup V where
  carrier := {δ | ∀ y, h (y+δ) = h y}
  zero_mem' := fun y => by rw [add_zero]
  add_mem' := by
    intro a b ha hb y
    have hg : ∀ y, h (y+b) = h y := hb
    rw [← add_assoc,hg];exact ha _
  neg_mem' := by
    intro a ha y
    have v : h (y + -a + a) = h (y + -a) := ha _
    simpa using v.symm

/-- The sum of row shifts has the sum of their constant increments.
This form avoids choosing representatives in a quotient group. -/
theorem accumulate {G : Type} [AddCommGroup G] (h : G → W)
    (p : I → G) (q : I → W) (ok : ∀ i x, h (x+p i) = h x + q i) (T : Finset I) (x : G) :
    h (x+∑ i ∈ T, p i) = h x + ∑ i ∈ T, q i := by
  classical
  induction T using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i T hi ih =>
    rw [sum_insert hi,sum_insert hi,← add_assoc,ih,ok,add_assoc]

variable [Fintype I] [Fintype V]

theorem undamaged_sum (m : Fintype.card I = Fintype.card V) (h0 : ∀ i, 0 ∈ S i)
    (hc : target a ∈ generated S univ) (H : Laws (member a S) f g h) :
    (∑ i, f i) + (∑ b, g b) - (∑ c, h c) = 0 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by rw [m]; exact Fintype.card_pos)
  have step (j : I) (b d : V) (hd : d ∈ S j) : h (b+a j+d) = f j + g b := by
    have he : offset a j b (b+a j+d) = d := by unfold offset;abel
    exact (H j b _ (by rwa [member,he])).symm
  have base (j : I) (b : V) : h (b+a j) = f j + g b := by
    simpa only [add_zero] using step j b 0 (h0 _)
  have inc (j : I) (b : V) : h (b+(a j-a i)) = h b + (f j-f i) := by
    have r : h b = f i + g (b-a i) := by simpa only [sub_add_cancel] using base i (b-a i)
    rw [show b+(a j-a i)=b-a i+a j by abel,base,r]
    abel
  have vanish : generated S univ ≤ periods h := by
    apply (AddSubgroup.closure_le _).mpr
    rintro d ⟨j,_,hd⟩ b
    have hp := step j (b-a j) d hd
    rwa [← base,sub_add_cancel] at hp
  have sm : (∑ j, a j) ∈ periods h := by
    have he := (periods h).neg_mem (vanish hc)
    simpa only [target,neg_neg] using he
  have key := accumulate h (fun j => a j-a i) (fun j => f j-f i) inc univ 0
  have hs : Fintype.card I • a i = 0 := by rw [m];exact card_nsmul_eq_zero
  simp only [sum_sub_distrib,sum_const,card_univ,hs,sub_zero] at key
  have hsum : h (0+∑ j, a j) = h 0 := sm 0
  rw [hsum] at key
  have fsum : ∑ j, f j = Fintype.card V • f i := by
    rw [m] at key
    exact sub_eq_zero.mp (add_left_cancel ((add_zero _).trans key)).symm
  have hsum2 : ∑ v, h v = ∑ v, h (v+a i) := (Equiv.sum_comp (Equiv.addRight (a i)) h).symm
  rw [hsum2, sum_congr rfl (fun v _ => base i v),sum_add_distrib,sum_const,card_univ,fsum,sub_self]

variable [DecidableEq I] [DecidableEq V]

theorem wide_row_unit (m : Fintype.card I = Fintype.card V)
    (h0 : ∀ i, 0 ∈ S i) (hu : RowCap R u) {i : I} (hi : u < (S i).card) :
    unit a S R ↔ target a ∈ generated S univ := by
  refine ⟨unit_necessary,fun hc => ?_⟩
  apply signed_of_potentials
  intro W inst f g h L
  have laws : Laws (survives a S R) f g h := by
    intro j b c live
    exact L _ _ _ ⟨notMem_empty _,by simp,by simp,live.1,live.2⟩
  simpa only [image_empty,sdiff_empty] using undamaged_sum m h0 hc (restore_all hu hi laws)

end Primrose.SignedPart
