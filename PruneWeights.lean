module

public import PruneSupport

@[expose] public section

/-! Exact rational strict weights. All sums are on the actual edge indices.
The calculation pairs the margins with an arbitrary scalar vertex price. -/
namespace Primrose.Pruning
open Finset

variable {r : ℕ}

def q (r : ℕ) : ℚ := 2*(2*(r:ℚ)+1)
def tQ (r : ℕ) : ℚ := 2*(r:ℚ)+1
def bQ (r : ℕ) : ℚ := r+2
def fQ (r : ℕ) : ℚ := 4*((r:ℚ)+1)
def denom (r : ℕ) : ℚ := fQ r * tQ r

def extra (g : T r) (i : I r) := out i - g
def hits (g : T r) : Finset (T r) := univ.image (extra g)

def scaled (g : T r) : Edge r → ℚ
  | .inl (.inl _) => q r
  | .inl (.inr (.inl _)) => q r
  | .inl (.inr (.inr _)) => fQ r
  | .inr (.inl _) => bQ r
  | .inr (.inr y) => bQ r + q r - if y ∈ hits g then q r else 0

lemma extra_inj (g : T r) : Function.Injective (extra g) :=
  fun _ _ h => out_inj (sub_left_inj.mp h)

lemma extra_shift {g : T r} (hg : 2*g = r-1) (i : I r) :
    extra g i - 1 = win i + g := by
  rw [extra,out,show win i + r - g - 1 = win i + ((r:T r)-1) - g by abel,
    ← hg,two_mul g]
  abel

lemma scaled_pos (g : T r) (e : Edge r) : 0 < scaled g e := by
  rcases e with (a|b|c) | (y|y) <;> simp only [scaled,q,bQ,fQ] <;>
    first | positivity | split <;> linarith [Nat.cast_nonneg (α:=ℚ) r]

lemma total_prices (p : Node r → ℚ) :
    (∑ v, p v) =
      (∑ j, p (X (ox j))) + (p (X (B r)) + ∑ i, p (X (ex i))) +
      ((∑ i, p (Y (ev i))) + (∑ y, p (Y (od y))) +
        ((∑ i, p (Z (ev i))) + ∑ z, p (Z (od z)))) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_option,X,Y,Z,ox,ex,B,od,ev]

lemma sum_extra (g : T r) (f : T r → ℚ) :
    (∑ y, (if y ∈ hits g then q r else 0) * f y) = q r * ∑ i, f (extra g i) := by
  have e (y : T r) : (if y ∈ hits g then q r else 0) * f y =
      if y ∈ hits g then q r * f y else 0 := by split <;> simp
  simp only [e,sum_ite_mem,univ_inter]
  rw [hits,sum_image (extra_inj g).injOn,mul_sum]

lemma sum_odd (g : T r) (c : I r → T r → T r) (hc : ∀ i, Function.Bijective (c i))
    (a : J r → ℚ) (b : I r → ℚ) (f : T r → ℚ) :
    (∑ j, ∑ i, (a j + b i + f (c i (disp g j)))) =
      ((r:ℚ)+1)*(∑ j, a j) + (tQ r+1)*(∑ i, b i) +
        (((r:ℚ)+1)*(∑ z, f z) + ∑ i, f (c i g)) := by
  have eq (i : I r) : (∑ j, f (c i (disp g j))) = f (c i g) + ∑ z, f z := by
    rw [Fintype.sum_option]
    exact congrArg (f (c i g) + ·) (Equiv.sum_comp (Equiv.ofBijective (c i) (hc i)) f)
  rw [sum_comm]
  simp only [sum_add_distrib,sum_const,card_univ,eq,Fintype.card_fin,
    show Fintype.card (J r) = 2*r+1+1 by simp [J,ZMod.card],
    nsmul_eq_mul,← mul_sum,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,tQ]
  ring

lemma sum_reg (hr : 0 < r) (p : Node r → ℚ) :
    (∑ i : Reg r, ∑ y : T r, cost p (ex i,od y,od (y+step i))) =
    tQ r*(∑ i, p (X (ex i))) + ((r:ℚ)-1)*((∑ y, p (Y (od y))) + ∑ z, p (Z (od z))) := by
  have he (i : Reg r) : (∑ y, p (Z (od (y + step i)))) = ∑ z, p (Z (od z)) :=
    Equiv.sum_comp (Equiv.addRight (step i)) (fun z => p (Z (od z)))
  simp only [cost,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,ZMod.card,
    he,nsmul_eq_mul,← mul_sum,Nat.cast_sub hr,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,tQ]
  ring

lemma sum_both {g : T r} (hg : 2*g = r-1) (p : Node r → ℚ) :
    (∑ e, scaled g (.inr e) * cost p (face e)) =
      (2*bQ r+q r) * (tQ r*p (X (B r)) + (∑ y, p (Y (od y))) + ∑ z, p (Z (od z))) -
      q r * (((r:ℚ)+1)*p (X (B r)) + (∑ i, p (Y (od (extra g i)))) +
        ∑ i, p (Z (od (win i+g)))) := by
  have he : (∑ y, p (Z (od (y-1)))) = ∑ z, p (Z (od z)) :=
    Equiv.sum_comp (Equiv.subRight 1) (fun z => p (Z (od z)))
  rw [Fintype.sum_sum_type]
  simp only [face,scaled,sub_mul,sum_sub_distrib,← mul_sum,sum_extra]
  simp only [cost,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,ZMod.card,
    he,nsmul_eq_mul,extra_shift hg,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,tQ]
  ring

lemma weight_identity (hr : 0 < r) {g : T r} (hg : 2*g = r-1) (p : Node r → ℚ) :
    (∑ e, scaled g e * cost p (edge g e)) = denom r * ∑ v, p v := by
  have h₁ := sum_odd g (fun i x => win i + x) (fun i => (Equiv.addLeft (win i)).bijective)
    (fun j => p (X (ox j))) (fun i => p (Y (ev i))) (fun z => p (Z (od z)))
  have h₂ := sum_odd g (fun i x => out i - x) (fun i => (Equiv.subLeft (out i)).bijective)
    (fun j => p (X (ox j))) (fun i => p (Z (ev i))) (fun y => p (Y (od y)))
  have h₃ := sum_reg hr p
  have hd (j : J r) (i : I r) :
      cost p (core g (.inr (.inl (j,i)))) =
        p (X (ox j)) + p (Z (ev i)) + p (Y (od (out i - disp g j))) := add_right_comm ..
  rw [Fintype.sum_sum_type,total_prices]
  change (∑ e, scaled g (.inl e) * cost p (core g e)) +
    (∑ e, scaled g (.inr e) * cost p (face e)) = _
  rw [sum_both hg,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,scaled,← mul_sum,hd]
  simp only [cost,core] at h₃ ⊢
  rw [h₁,h₂,h₃]
  unfold extra denom tQ q fQ bQ
  ring

lemma unit_scaled {g : T r} {w : Edge r → ℚ} {D : ℚ} (hd : 0 < D)
    (he : ∀ p, (∑ e, w e * cost p (edge g e)) = D * ∑ v, p v) :
    UnitMargins (edge g) (fun e => w e / D) := by
  rw [test_unit]
  intro p
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,← sum_mul,he]
  rw [← div_eq_mul_inv,mul_div_cancel_left₀ _ hd.ne']

end Primrose.Pruning
