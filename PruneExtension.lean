module

public import PrunePotentials

@[expose] public section

namespace Primrose.Pruning
open Finset

variable {r : ℕ} {W : Type} [AddCommGroup W]

lemma twice_triangular (n : ℕ) (K : Type) [CommRing K] :
    (∑ i : Fin n, (2:K)*((i.val:K)+1)) = n*((n:K)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring

lemma step_sum (hr : 0 < r) : (∑ i : Reg r, step i) = (r+1:ℕ) • (r:T r) + 1 := by
  have h : ((r-1:ℕ):T r) + 1 = r := by
    rw [← Nat.cast_succ, show (r-1).succ = r by omega]
  unfold step
  rw [twice_triangular,h,nsmul_eq_mul,Nat.cast_succ]
  have h' := two_r r
  rw [show ((r-1:ℕ):T r) = r-1 from eq_sub_of_add_eq h]
  calc
    _ = ((r:T r)+1)*r + -(2*(r:T r)) := by ring
    _ = _ := by rw [h',neg_neg]

lemma sum_T (r : ℕ) : (∑ y : T r, y) = 0 := by
  have h : (∑ y : T r, -y) = ∑ y : T r, y := Equiv.sum_comp (Equiv.neg (T r)) id
  rw [sum_neg_distrib] at h
  have hd : 2 * (∑ y : T r, y) = 0 := by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp h
  calc
    _ = (2*(r:T r)+2) * (∑ y : T r, y) := by rw [two_r]; ring
    _ = 0 := by rw [add_mul,mul_comm 2 (r:T r),mul_assoc,hd,mul_zero,add_zero]

lemma sum_prices (hr : 0 < r) (g : T r) (U V A H : W) (χ : T r →+ W) :
    ∑ v, prices g U V A H χ v = H - (U+V-A) + χ 1 + χ g := by
  have hc : ∑ i : Reg r, χ (step i) = (r+1) • χ r + χ 1 := by
    rw [← map_sum,step_sum hr,map_add,map_nsmul]
  simp only [Fintype.sum_sum_type,Fintype.sum_option,prices,disp,Option.getD_none,
    Option.getD_some,out,map_add,sum_neg_distrib,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,ZMod.card,hc]
  have hz : (∑ y, χ y) = 0 := by rw [← map_sum,sum_T,map_zero]
  simp only [hz,show Fintype.card (J r) = 2*r+1+1 by simp [J,ZMod.card]]
  have reduce (a : W) : (r-1) • a = r • a - a := by
    apply eq_sub_of_add_eq
    rw [← succ_nsmul,show r-1+1 = r by omega]
  simp only [reduce,two_mul,add_nsmul,one_smul,smul_add,smul_sub]
  abel

lemma sum_face (g : T r) (U V A H : W) (χ : T r →+ W) (b : PairB r → ℤ)
    (hb : (∑ e, b e) = 1) :
    value (prices g U V A H χ) (inc ℤ face b) =
      H - (U+V-A) + χ 1 - subtotal b • χ 1 := by
  rw [Fintype.sum_sum_type] at hb
  rw [value_inc,Fintype.sum_sum_type]
  simp only [prices_id,prices_shift,← sum_smul,subtotal]
  rw [smul_add,← add_assoc,← add_smul,hb,one_smul]
  rw [show (∑ y, b (.inr y)) = 1 - ∑ y, b (.inl y) from eq_sub_of_add_eq' hb,
    sub_smul,one_smul]
  abel

lemma obstruction (hr : 0 < r) (g : T r) (U V A H : W) (χ : T r →+ W)
    (b : PairB r → ℤ) (hb : (∑ e, b e) = 1) :
    value (prices g U V A H χ) (1 - inc ℤ face b) = χ (g + ((subtotal b : ℤ) : T r)) := by
  rw [map_sub,value_one,sum_prices hr,sum_face _ _ _ _ _ _ _ hb,map_add,
    show ((subtotal b : ℤ) : T r) = subtotal b • (1:T r) by simp, map_zsmul]
  abel

/-- Proposition 16, arbitrary integer prescriptions on all 2t B edges.
The sum-one condition is also necessary, rather than an external hypothesis. -/
theorem signed_extension (hr : 0 < r) (g : T r) (b : PairB r → ℤ) :
    Extends g b ↔ (∑ e, b e) = 1 ∧ ((subtotal b : ℤ) : T r) = -g := by
  constructor
  · intro h
    have hb := B_total h
    refine ⟨hb,?_⟩
    have hz := (in_range_iff _ _).mp ((extends_iff _ _).mp h)
      (prices g 0 0 0 0 (AddMonoidHom.id (T r))) (fun _ => prices_core ..)
    rw [obstruction hr _ _ _ _ _ _ _ hb,AddMonoidHom.id_apply] at hz
    exact eq_neg_of_add_eq_zero_right hz
  · rintro ⟨hb,ha⟩
    rw [extends_iff,in_range_iff]
    intro W inst p hp
    obtain ⟨U,V,A,H,χ,rfl⟩ := normal_form hr g p hp
    rw [obstruction hr _ _ _ _ _ _ _ hb,ha,add_neg_cancel,map_zero]

theorem signed_full (hr : 0 < r) (g : T r) (w : Edge r → ℤ) (h : UnitMargins (edge g) w) :
    (∑ e : PairB r, w (.inr e)) = 1 ∧
      ((subtotal (fun e => w (.inr e)) : ℤ) : T r) = -g := by
  apply (signed_extension hr g _).mp
  refine ⟨fun e => w (.inl e),?_⟩
  have hw : assemble (fun e => w (.inr e)) (fun e => w (.inl e)) = w := by
    funext e
    cases e <;> rfl
  rwa [hw]


end Primrose.Pruning
