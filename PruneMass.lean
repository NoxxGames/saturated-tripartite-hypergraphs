module

public import PruneExtension

@[expose] public section

/-! Sharp integer minimum on the physical B row. No bounds are imposed on
the signed completion off this row. -/
namespace Primrose.Pruning
open Finset

variable {r : ℕ}

def Valid (g : T r) : Prop :=
  (r = 1 ∧ g = 1) ∨ (2 ≤ r ∧ 2*g = r - 1)

def optimal (r : ℕ) : ℤ :=
  if r = 1 then -1 else if r%2 = 0 then ((r/2:ℕ):ℤ)+1 else -((r/2:ℕ):ℤ)

def chosen (r : ℕ) : T r := -((optimal r : ℤ) : T r)

def minimum (r : ℕ) : ℤ := max 1 ((r/2:ℕ):ℤ)

lemma valid_chosen (hr : 0 < r) : Valid (chosen r) := by
  by_cases h : r = 1
  · exact Or.inl ⟨h,by simp [chosen,optimal,h]⟩
  right
  refine ⟨by omega,?_⟩
  have hn : -2 * optimal r = (r:ℤ) - 1 ∨ -2 * optimal r = (r:ℤ) - 1 - (2*r+1:ℕ) := by
    unfold optimal
    split_ifs <;> omega
  rcases hn with he | he
  · have hh := congrArg (fun a : ℤ => (a : T r)) he
    push_cast at hh
    unfold chosen
    simpa only [neg_mul,mul_neg] using hh
  · have hh := congrArg (fun a : ℤ => (a : T r)) he
    simp only [Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_sub,Int.cast_natCast,
      Int.cast_one,ZMod.natCast_self,sub_zero] at hh
    unfold chosen
    simpa only [neg_mul,mul_neg] using hh

lemma valid_unique {g : T r} (h : Valid g) : g = chosen r := by
  rcases h with ⟨h,rfl⟩ | ⟨hr,h⟩
  · simp [chosen,optimal,h]
  obtain hh|⟨_,hh⟩ := valid_chosen (r:=r) (by omega)
  · omega
  have ht : 2 * g = 2 * chosen r := h.trans hh.symm
  have hi : (r + 1 : T r) * 2 = 1 := by rw [mul_comm,mul_add,two_r]; ring
  have he := congrArg (fun z : T r => (r+1)*z) ht
  simpa only [← mul_assoc,hi,one_mul] using he

def loss (a : ℤ) : ℤ := max 0 (-a) + max 0 (a-1)
def negative {E : Type} [Fintype E] (w : E → ℤ) : ℤ := ∑ e, max 0 (-w e)
def rowLoss (w : Edge r → ℤ) : ℤ := negative (fun e : PairB r => w (.inr e))

lemma optimal_facts (hr : 0 < r) :
    loss (optimal r) = minimum r ∧ (optimal r).natAbs ≤ 2*r+1 ∧
    (1 - optimal r).natAbs ≤ 2*r+1 ∧
    minimum r ≤ optimal r + (2*r+1:ℕ) - 1 ∧ minimum r ≤ (2*r+1:ℕ) - optimal r := by
  unfold loss optimal minimum
  split_ifs <;> omega

lemma nearest (hr : 0 < r) {a : ℤ} (h : (a:T r) = -chosen r) :
    minimum r ≤ loss a := by
  rw [chosen,neg_neg] at h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - optimal r) (2*r+1)).mp
    (by rw [Int.cast_sub,h,sub_self])
  obtain ⟨k,hk⟩ := hd
  obtain ⟨he,_,_,hu,hl⟩ := optimal_facts hr
  rcases lt_trichotomy k 0 with hn|hz|hp
  · have hh := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega)
      (show 0 ≤ ((2*r+1:ℕ):ℤ) by omega)
    rw [mul_neg_one] at hh
    unfold loss
    omega
  · rw [hz,mul_zero,sub_eq_zero] at hk
    rw [hk,he]
  · have hh := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega)
      (show 0 ≤ ((2*r+1:ℕ):ℤ) by omega)
    rw [mul_one] at hh
    unfold loss
    omega

lemma miss (hr : 0 < r) {g : T r} (hg : Valid g) : -g ≠ 0 ∧ -g ≠ 1 := by
  rw [valid_unique hg]
  constructor
  · intro h
    have hh := nearest hr (a:=0) (by simp [h])
    unfold minimum loss at hh
    omega
  · intro h
    have hh := nearest hr (a:=1) (by simp [h])
    unfold minimum loss at hh
    omega

lemma loss_le {E : Type} [Fintype E] (w : E → ℤ) :
    max 0 (-(∑ e, w e)) ≤ negative w := by
  rw [negative,← sum_neg_distrib]
  exact max_le (sum_nonneg fun _ _ => le_max_left ..) (sum_le_sum fun _ _ => le_max_right ..)

lemma bound_B {b : PairB r → ℤ} (hb : ∑ e, b e = 1) :
    loss (subtotal b) ≤ negative b := by
  rw [Fintype.sum_sum_type] at hb
  have h := add_le_add (loss_le (fun y => b (.inl y))) (loss_le (fun y => b (.inr y)))
  rw [negative,Fintype.sum_sum_type]
  unfold loss subtotal
  rw [show (∑ y, b (.inl y)) - 1 = -(∑ y, b (.inr y)) by omega]
  exact h

lemma spread (a : ℤ) (ha : a.natAbs ≤ 2*r+1) :
    ∃ w : T r → ℤ, (∑ y, w y) = a ∧ negative w = max 0 (-a) ∧ ∀ y, |w y| ≤ 1 := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s:= (univ : Finset (T r))) (n:=a.natAbs)
    (by simpa only [card_univ,ZMod.card] using ha)
  by_cases hn : a < 0
  · refine ⟨fun y => if y ∈ s then -1 else 0,?_,?_,?_⟩
    · simp only [sum_ite_mem,univ_inter,sum_const,hs,nsmul_eq_mul]
      omega
    · have he (y : T r) : max 0 (-(if y ∈ s then (-1:ℤ) else 0)) =
          if y ∈ s then 1 else 0 := by split <;> omega
      simp only [negative,he,sum_ite_mem,univ_inter,sum_const,hs,nsmul_eq_mul]
      omega
    · intro y; dsimp only; split <;> norm_num
  · refine ⟨fun y => if y ∈ s then 1 else 0,?_,?_,?_⟩
    · simp only [sum_ite_mem,univ_inter,sum_const,hs,nsmul_eq_mul]
      omega
    · have he (y : T r) : max 0 (-(if y ∈ s then (1:ℤ) else 0)) = 0 := by split <;> omega
      simp only [negative,he,sum_const_zero]
      omega
    · intro y; dsimp only; split <;> norm_num

theorem mass_lower (hr : 0 < r) {g : T r} (hg : Valid g)
    (w : Edge r → ℤ) (hw : UnitMargins (edge g) w) : minimum r ≤ rowLoss w := by
  obtain ⟨hb,ha⟩ := signed_full hr g w hw
  rw [valid_unique hg] at ha
  exact (nearest hr ha).trans (bound_B hb)

theorem mass_attained (hr : 0 < r) {g : T r} (hg : Valid g) :
    ∃ w : Edge r → ℤ, UnitMargins (edge g) w ∧ rowLoss w = minimum r ∧
      ∀ e : PairB r, |w (.inr e)| ≤ 1 := by
  obtain ⟨he,ha,hb,_⟩ := optimal_facts hr
  obtain ⟨u,hu,lu,bu⟩ := spread _ ha
  obtain ⟨v,hv,lv,bv⟩ := spread _ hb
  let b : PairB r → ℤ := Sum.elim u v
  have h : Extends g b := by
    rw [signed_extension hr,Fintype.sum_sum_type]
    constructor
    · change (∑ y, u y) + (∑ y, v y) = 1
      rw [hu,hv,add_sub_cancel]
    · change ((∑ y, u y : ℤ) : T r) = -g
      rw [hu,valid_unique hg,chosen,neg_neg]
  obtain ⟨w,hw⟩ := h
  refine ⟨assemble b w,hw,?_,?_⟩
  · change negative b = _
    rw [negative,Fintype.sum_sum_type]
    change negative u + negative v = _
    rw [lu,lv,← he,loss]
    omega
  · rintro (y|y)
    · exact bu y
    · exact bv y

theorem negative_minimum (hr : 0 < r) {g : T r} (hg : Valid g) :
    IsLeast {n : ℤ | ∃ w : Edge r → ℤ, UnitMargins (edge g) w ∧ rowLoss w = n}
      (max 1 ((r/2:ℕ):ℤ)) := by
  obtain ⟨w,hw,h,_⟩ := mass_attained hr hg
  refine ⟨⟨w,hw,h⟩,?_⟩
  rintro n ⟨v,hv,rfl⟩
  exact mass_lower hr hg v hv



end Primrose.Pruning
