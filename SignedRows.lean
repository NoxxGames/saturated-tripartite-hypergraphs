module

public import DenseAddition
public import SignedTen

@[expose] public section

/-! From densely surviving addition cells to all possible potentials.
A function on each part taking values in an arbitrary abelian group
is a potential when f(i) + g(y) = h(z) on each surviving triple. -/
namespace Primrose.SignedPart
open Finset Ten

variable {I V W : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V] [AddCommGroup W]
variable {a : I → V} {S : I → Finset V} {T : Finset I} {y z : I → V}
  {R : I → V → V → Prop} {u : ℕ} {f : I → W} {g h : V → W}

/-- Untouched incidence at a surviving physical position. -/
def Live (a : I → V) (S : I → Finset V) (T : Finset I) (y z : I → V)
    (R : I → V → V → Prop) (i : I) (b c : V) : Prop :=
  i ∉ T ∧ b ∉ T.image y ∧ c ∉ T.image z ∧ offset a i b c ∈ S i ∧ ¬ R i b c

def Laws (E : I → V → V → Prop) (f : I → W) (g h : V → W) : Prop :=
  ∀ i b c, E i b c → f i + g b = h c

/-- The affine conclusion for all integer-presentation arguments, including
repeated rows. Its assumptions range over all abelian target groups W. -/
def Regular (a : I → V) (S : I → Finset V) (T : Finset I) (y z : I → V)
    (R : I → V → V → Prop) : Prop :=
  ∀ {W : Type} [AddCommGroup W] (f : I → W) (g h : V → W),
    Laws (Live a S T y z R) f g h →
    ∃ (D : V →+ W) (p q : W),
      (∀ i ∉ T, f i = p + D (a i)) ∧ (∀ b ∉ T.image y, g b = q + D b) ∧
      (∀ c ∉ T.image z, h c = p + q + D c) ∧ generated S (univ \ T) ≤ D.ker

/-- Recover all physical rows from the column and symbol formulae, including
the exceptional row. Each surviving allowed offset kills its increment. -/
theorem recover_rows (hu : Damage.budget R u) (safe : 2*T.card+u < Fintype.card V)
    (h0 : ∀ i, 0 ∈ S i) (H : Laws (Live a S T y z R) f g h)
    {D : V →+ W} {p q : W}
    (hg : ∀ b ∉ T.image y, g b = q + D b)
    (hh : ∀ c ∉ T.image z, h c = p + q + D c) :
    (∀ i ∉ T, f i = p + D (a i)) ∧ generated S (univ \ T) ≤ D.ker := by
  have every (i : I) (hi : i ∉ T) (δ : V) (hδ : δ ∈ S i) : f i = p + D (a i) + D δ := by
    have hY : (T.image y).card ≤ T.card := card_image_le
    have hZ : (T.image z).card ≤ T.card := card_image_le
    obtain ⟨b,hb,hc,free⟩ := ((Most.outside (T.image y)).both
      (((Most.outside (T.image z)).via (Equiv.addLeft (a i+δ))).both
       (on_row hu i (fun b => a i+δ+b)))).pick (by omega)
    have off : offset a i b (a i+δ+b) = δ := by unfold offset; abel
    have eq := H i b (a i+δ+b) ⟨hi,hb,hc,by rwa [off],free⟩
    rw [hg b hb, hh (a i+δ+b) hc, map_add, map_add] at eq
    calc
      _ = f i + (q + D b) - (q + D b) := by abel
      _ = _ := by rw [eq];abel
  have hf (i : I) (hi : i ∉ T) : f i = p + D (a i) := by
    simpa only [map_zero,add_zero] using every i hi 0 (h0 i)
  refine ⟨hf,(AddSubgroup.closure_le _).mpr ?_⟩
  rintro δ ⟨i,hi,hδ⟩
  have hhit := (mem_sdiff.mp hi).2
  have e := every i hhit δ hδ
  rw [hf i hhit] at e
  exact AddMonoidHom.mem_ker.mpr (add_left_cancel ((add_zero _).trans e).symm)

/-- Use any row-label representative map on the live labels. -/
theorem regular_of_representatives (h0 : ∀ i, 0 ∈ S i) (hu : Damage.budget R u)
    (safe : 2*T.card+u < Fintype.card V) (A : Finset V) (i : V → I)
    (hrep : ∀ x ∉ A, i x ∉ T ∧ a (i x) = x)
    (room : Room A (T.image y) (T.image z) u) :
    Regular a S T y z R := by
  intro W inst f g h H
  have good : Agrees A (T.image y) (T.image z)
      (fun x b => ¬ R (i x) b (x+b)) (fun x => f (i x)) g h := by
    intro x hx b hb hc mask
    obtain ⟨live,eq⟩ := hrep x hx
    exact H _ _ _ ⟨live,hb,hc, by simpa [offset,eq] using h0 (i x),mask⟩
  obtain ⟨D,p,q,_,hg,hh⟩ := good.affine (thin_mask hu i) room
  obtain ⟨hf,hkill⟩ := recover_rows hu safe h0 H hg hh
  exact ⟨D,p,q,hf,hg,hh,hkill⟩

/-- Both bounds are those in the signed part of Lemma 5. -/
theorem regular_of_near (h0 : ∀ i, 0 ∈ S i)
    (e : I ≃ V) (b : I) (ha : ∀ i, i ≠ b → a i = e i)
    (hu : Damage.budget R u)
    (hm : 4*T.card+3*u+3 ≤ Fintype.card V)
    (hm' : 4*(T.card+u) < Fintype.card V) :
    Regular a S T y z R := by
  let A := insert (e b) (T.image e)
  have hA : A.card ≤ T.card+1 := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  have hY : (T.image y).card ≤ T.card := card_image_le
  have hZ : (T.image z).card ≤ T.card := card_image_le
  refine @regular_of_representatives I V _ _ _ _ _ a S T y z R u h0 hu (by omega) A e.symm ?_ ?_
  · intro x hx
    have ne : e.symm x ≠ b := by
      intro h
      exact hx (mem_insert.mpr (Or.inl (by rw [← h, e.apply_symm_apply])))
    refine ⟨?_,(ha _ ne).trans (e.apply_symm_apply _)⟩
    exact fun hi => hx (mem_insert_of_mem (mem_image.mpr ⟨e.symm x,hi,e.apply_symm_apply _⟩))
  · exact ⟨by omega, by omega, by omega, by omega⟩

/-- An affine solution of the dual relations kills the physical unit demand. -/
theorem kills_unit (H : Regular a S T y z R)
    (card : Fintype.card I = Fintype.card V) (hleg : legal a S T y z)
    (hc : target a - (∑ i ∈ T, offset a i (y i) (z i)) ∈ generated S (univ \ T))
    (L : Laws (Live a S T y z R) f g h) :
    (∑ i ∈ univ \ T, f i) + (∑ b ∈ univ \ T.image y, g b) -
      (∑ c ∈ univ \ T.image z, h c) = 0 := by
  obtain ⟨D,p,q,hf,hg,hh,hker⟩ := H f g h L
  have hd : D (target a - ∑ i ∈ T, offset a i (y i) (z i)) = 0 :=
    AddMonoidHom.mem_ker.mp (hker hc)
  rw [← balance_eq_charge hleg,map_sub,map_sub,map_sum,map_sum,map_sum] at hd
  rw [sum_congr rfl (fun i hi => hf i (mem_sdiff.mp hi).2),
      sum_congr rfl (fun b hb => hg b (mem_sdiff.mp hb).2),
      sum_congr rfl (fun c hd => hh c (mem_sdiff.mp hd).2)]
  simp only [sum_add_distrib,sum_const,card_univ_sdiff,card_image_of_injOn hleg.1,
    card_image_of_injOn hleg.2.1,card]
  rw [← neg_eq_zero]
  convert hd using 1
  abel

end Primrose.SignedPart
