module

public import ReachBox

@[expose] public section

/-! Physical placement, row splitting and exact counting for the cyclic families. -/
namespace Primrose

open Finset Ten

namespace Construction
section Group
variable {V : Type} [AddCommGroup V] [DecidableEq V] [Fintype V]

/-- A single baseline replacement works also in cyclic groups of even order,
where the sum of all group labels need not be zero. -/
def change (L : V) : V → V :=
  Function.update (fun v => v) 0 (-L - ∑ v : V, v)

lemma outside (L : V) {i : V} (hi : i ≠ 0) : change L i = i :=
  Function.update_of_ne hi _ _

lemma target_change (L : V) : Ten.target (change L) = L := by
  unfold Ten.target change
  rw [sum_update_of_mem (mem_univ 0), sdiff_singleton_eq_erase,
      sum_erase univ (f:=fun v : V => v) rfl, sub_add_cancel,neg_neg]

lemma complete {S : V → Finset V} (L : V) (hz : ∀ i, (0:V) ∈ S i)
    {u : V} (hn : u ≠ 0) (hu : u ∈ S (-u)) :
    completePairs (change L) S := by
  refine ⟨?_,?_,?_⟩
  · intro i y
    exact ⟨change L i+y,by simpa [member,offset] using hz i⟩
  · intro i z
    exact ⟨z-change L i,by simpa [member,offset] using hz i⟩
  · intro y z
    by_cases h : z-y=0
    · exact ⟨-u,by simpa [member,offset,h,outside L (neg_ne_zero.mpr hn)] using hu⟩
    · exact ⟨z-y,by simpa [member,offset,outside L h] using hz (z-y)⟩
end Group

/-- Distribute a given width among exactly k positive rows. -/
lemma distribute {I : Type} [DecidableEq I] (T : Finset I) {k w : ℕ}
    (hk : 1 ≤ k) (hT : k ≤ T.card) (hw : k ≤ w) :
    ∃ W : I → ℕ, (∑ i ∈ T, W i) = w ∧ (T.filter fun i => 0 < W i).card = k := by
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq hT
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < A.card by omega)
  let W := fun i => (if i ∈ A then 1 else 0) + (if i = j then w-k else 0)
  have h : (T.filter fun i => 0 < W i) = A := by
    ext i
    rw [mem_filter]
    by_cases he : i = j
    · subst i
      simp [W,hj,hA hj]
    by_cases ha : i ∈ A
    · simp [W,ha,hA ha]
    · simp [W,ha,he]
  refine ⟨W,?_,by rw [h,hc]⟩
  unfold W
  rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hA,
    sum_ite_eq' T j (fun _ => w-k), ite_eq_left (hA hj)]
  simpa [hc] using Nat.add_sub_of_le hw

end Construction

namespace Cyclic

variable {m : ℕ} [NeZero m] {w k a b : ℕ}

lemma gen_one {S : Finset (ZMod m)} (h : (1 : ZMod m) ∈ S) :
    AddSubgroup.closure (S : Set (ZMod m)) = ⊤ := by
  apply top_unique
  intro z _
  have hz := (AddSubgroup.closure (S : Set (ZMod m))).nsmul_mem
    (show (1 : ZMod m) ∈ AddSubgroup.closure (S : Set (ZMod m)) from
      AddSubgroup.subset_closure h) z.val
  rwa [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] at hz

lemma gen_coprime {S : Finset (ZMod m)} (h : (a:ZMod m) ∈ S) (co : a.Coprime m) :
    AddSubgroup.closure (S : Set (ZMod m)) = ⊤ := by
  let H := AddSubgroup.closure (S : Set (ZMod m))
  let u := ZMod.unitOfCoprime a co
  have hu : (u : ZMod m) ∈ H := by
    rw [show (u : ZMod m) = a from ZMod.coe_unitOfCoprime a co]
    exact AddSubgroup.subset_closure h
  have he := H.nsmul_mem hu ((↑(u⁻¹) : ZMod m)).val
  rw [nsmul_eq_mul,ZMod.natCast_zmod_val,Units.inv_mul] at he
  apply top_unique
  intro z _
  have ht := H.nsmul_mem he z.val
  rwa [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] at ht

omit [NeZero m] in
lemma minus_one (hm : 1 ≤ m) : (-1 : ZMod m).val = m-1 := by
  have ht : (↑(m-1) : ZMod m) = -1 := by rw [Nat.cast_sub hm, ZMod.natCast_self, Nat.cast_one,zero_sub]
  rw [← ht, ZMod.val_natCast_of_lt (by omega)]

omit [NeZero m] in
lemma minus_two (hm : 2 ≤ m) : (-1-1 : ZMod m).val = m-2 := by
  have ht : (↑(m-2) : ZMod m) = -1-1 := by
    rw [Nat.cast_sub hm, ZMod.natCast_self, Nat.cast_ofNat]
    ring
  rw [← ht, ZMod.val_natCast_of_lt (by omega)]

omit [NeZero m] in
lemma one_not_zero (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  intro e
  have := ZMod.val_one_eq_one_mod m
  rw [e,ZMod.val_zero,Nat.mod_eq_of_lt (by omega)] at this
  omega

lemma one_low (hm : 2 ≤ m) (hw : 1 ≤ w) : (1 : ZMod m) ∈ low m w := by
  rw [in_low,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hm]
  exact hw

/-- The eventual physical transfer can use this statement without any
hypothesis about the number of deleted triples or the intended test depth. -/
def Good (m k : ℕ) [NeZero m] (R : ZMod m → Finset (ZMod m)) : Prop :=
  (∀ i, 0 ∈ R i) ∧ saturated R univ (-1) ∧ (1 : ZMod m) ∈ R (-1) ∧
  (special R univ).card = k+1 ∧
  ∀ i ∈ special R univ, AddSubgroup.closure (R i : Set (ZMod m)) = ⊤

namespace Profile

variable (P : Profile m w)

lemma last_zero (hm : 2 ≤ m) : (0 : ZMod m) ∈ finalRow (-1) P.S := by
  rw [final_mem,sub_zero]
  intro h
  have hh := P.cap _ h
  rw [minus_one (by omega)] at hh
  omega

lemma last_gen (hm : 2 ≤ m) : (1 : ZMod m) ∈ finalRow (-1) P.S := by
  rw [final_mem]
  intro h
  have hh := P.cap _ h
  rw [minus_two hm] at hh
  omega

lemma last_big (hm : 2 ≤ m) : 1 < (finalRow (-1) P.S).card :=
  one_lt_card.mpr ⟨1,P.last_gen hm,0,P.last_zero hm,one_not_zero hm⟩

def rows (W : ZMod m → ℕ) (i : ZMod m) : Finset (ZMod m) :=
  if i = -1 then finalRow (-1) P.S else if i = 0 then P.B else low m (W i)

lemma low_eq {W : ZMod m → ℕ} {i : ZMod m}
    (hi : i ∈ ((univ : Finset (ZMod m)).erase (-1)).erase 0) :
    P.rows W i = low m (W i) := by
  have h := (mem_erase.mp hi).1
  have h' := (mem_erase.mp (mem_of_mem_erase hi)).1
  simp [rows,h,h']

lemma build (hm : 3 ≤ m) (hk : 2 ≤ k) (hk' : k+1 ≤ m) (hw : k-1 ≤ w) :
    ∃ R, Good m k R ∧
      (∑ i, (R i).card) + 2 = m + w + P.B.card + (m - P.S.card) := by
  let T := ((univ : Finset (ZMod m)).erase (-1)).erase 0
  have nz : (0 : ZMod m) ≠ -1 := Ne.symm (neg_ne_zero.mpr (one_not_zero (by omega)))
  have h0 : (0:ZMod m) ∈ (univ : Finset (ZMod m)).erase (-1) :=
    mem_erase.mpr ⟨nz,mem_univ _⟩
  have hT : T.card + 2 = m := by
    unfold T
    rw [card_erase_of_mem h0,card_erase_of_mem (mem_univ _), card_univ,ZMod.card]
    omega
  obtain ⟨W,hwidth,hwpos⟩ := Construction.distribute T (k:=k-1) (w:=w)
    (by omega) (by omega) hw
  let R := P.rows W
  have hR : R (-1) = finalRow (-1) P.S := by simp [R,rows]
  have hB : R 0 = P.B := by simp [R,rows,nz]
  have hlow : ∀ j ∈ T, R j = low m (W j) := fun _ hj => P.low_eq hj
  have hc : ∀ i ∈ T, (R i).card = W i + 1 := by
    intro i hi
    have h := single_le_sum (f:=W) (s:=T) (fun _ _ => Nat.zero_le _) hi
    rw [hlow i hi,low_size (by have := P.small; omega)]
  have hzero : ∀ i, 0 ∈ R i := by
    intro i
    unfold R rows
    split
    · exact P.last_zero (by omega)
    split
    · exact P.zero
    exact low_zero _ _
  have hl : 1 < (R (-1)).card := by rw [hR];exact P.last_big (by omega)
  have hb : 1 < (R 0).card := by rw [hB];exact P.oneMore
  refine ⟨R,⟨hzero, P.saturated_rows (mem_univ _) h0 hB hlow hwidth hR,
      by rw [hR]; exact P.last_gen (by omega), ?_, ?_⟩, ?_⟩
  · have hrow : T.filter (fun i => 1 < (R i).card) = T.filter (fun i => 0 < W i) := by
      apply filter_congr
      intro i hi
      rw [hc i hi]
      omega
    have hs : ((special R univ).erase (-1)).erase 0 = T.filter (fun i => 1 < (R i).card) := by
      simp only [special, T,filter_erase]
    have h₁ : -1 ∈ special R univ := mem_filter.mpr ⟨mem_univ _,hl⟩
    have h₂ : 0 ∈ (special R univ).erase (-1) := mem_erase.mpr ⟨nz,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
    rw [hrow] at hs
    rw [← hs] at hwpos
    have := card_erase_add_one h₁
    have h := card_erase_add_one h₂
    omega
  · intro i hi
    by_cases h : i = -1
    · rw [h,hR];exact gen_one (P.last_gen (by omega))
    by_cases h' : i = 0
    · rw [h',hB];exact P.gen
    have hin : i ∈ T := mem_erase.mpr ⟨h',mem_erase.mpr ⟨h,mem_univ _⟩⟩
    have hbig := (mem_filter.mp hi).2
    rw [hc i hin] at hbig
    rw [hlow i hin]
    exact gen_one (one_low (by omega) (by omega))
  · have hW : (∑ i ∈ T, (R i).card) = w+T.card := by
      rw [sum_congr rfl hc,sum_add_distrib,hwidth,sum_const,smul_eq_mul,mul_one]
    have hsum := sum_erase_add univ (fun i => (R i).card) (mem_univ (-1:ZMod m))
    have hsum' := sum_erase_add _ (fun i => (R i).card) h0
    change (∑ i ∈ T, (R i).card) + (R 0).card = _ at hsum'
    rw [hW,hB] at hsum'
    rw [← hsum',hR,final_size,ZMod.card] at hsum
    omega

end Profile

end Cyclic

end Primrose
