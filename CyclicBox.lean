module

public import Theorem2

@[expose] public section

/-!
# Cyclic rectangles and the two erosions (v10, §4, Lemma 6)

The protected gaps are tested in natural representatives before reducing
modulo m. The coprimality hypothesis is only needed for generation later.
-/

namespace Primrose.Cyclic

open Finset

variable {V : Type} [AddCommGroup V] [DecidableEq V]

def blocks (S : Finset V) (x : V) : Prop := ∀ s ∈ S, x + s ∈ S

/-- The inverse image of the missing values under the reflection about L. -/
def finalRow [Fintype V] (L : V) (S : Finset V) : Finset V :=
  Sᶜ.image (fun x => L - x)

lemma final_mem [Fintype V] {L x : V} {S : Finset V} :
    x ∈ finalRow L S ↔ L - x ∉ S := by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    rw [sub_sub_cancel]
    exact mem_compl.mp ht
  · intro h
    exact mem_image.mpr ⟨L-x,mem_compl.mpr h,sub_sub_cancel _ _⟩

lemma final_size [Fintype V] (L : V) (S : Finset V) :
    (finalRow L S).card = Fintype.card V - S.card := by
  rw [finalRow,card_image_of_injective _ sub_right_injective,card_compl]

/-- If the only shift taking S inside itself is zero, the reflected
complement fills exactly the complement of the target. -/
theorem final_sum [Fintype V] {S : Finset V}
    (aperiodic : ∀ x, blocks S x → x = 0) (L z : V) :
    (∃ s ∈ S, ∃ c ∈ finalRow L S, s+c = z) ↔ z ≠ L := by
  constructor
  · rintro ⟨s,hs,c,hc,rfl⟩ heq
    exact (final_mem.mp hc) (by rw [← heq,add_sub_cancel_right]; exact hs)
  · intro hne
    by_contra hn
    have h : blocks S (L-z) := by
      intro s hs
      by_contra hb
      apply hn
      refine ⟨s,hs,z-s,final_mem.mpr ?_,add_sub_cancel _ _⟩
      rwa [show L-(z-s) = L-z+s by abel]
    exact hne (sub_eq_zero.mp (aperiodic _ h)).symm

variable {m : ℕ} [NeZero m] {w a b : ℕ}

def low (m w : ℕ) [NeZero m] : Finset (ZMod m) :=
  univ.filter fun z => z.val ≤ w

lemma in_low (z : ZMod m) : z ∈ low m w ↔ z.val ≤ w := by simp [low]

lemma low_zero (m w : ℕ) [NeZero m] : (0 : ZMod m) ∈ low m w := by simp [in_low]

lemma low_cast (v : ℕ) (h : v < m) : (↑v : ZMod m) ∈ low m w ↔ v ≤ w := by
  rw [in_low, ZMod.val_natCast_of_lt h]

lemma low_size (hw : w < m) : (low m w).card = w + 1 := by
  let f := fun v : ℕ => (↑v : ZMod m)
  have hrepr : ∀ i ∈ range (w+1), (f i).val = i := by
    intro i hi
    have := mem_range.mp hi
    exact ZMod.val_natCast_of_lt (by omega)
  have image : (range (w+1)).image f = low m w := by
    ext v
    rw [in_low,mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      rw [hrepr i hi]
      have := mem_range.mp hi
      omega
    · intro h
      exact ⟨v.val,mem_range.mpr (by omega),ZMod.natCast_zmod_val v⟩
  have hinj : Set.InjOn f ↑(range (w+1)) := by
    intro i hi j hj he
    exact (hrepr i hi).symm.trans ((congrArg ZMod.val he).trans (hrepr j hj))
  rw [← image,card_image_of_injOn hinj,card_range]

lemma split_low {u v : ℕ} (h : u + v < m) (z : ZMod m) :
    z ∈ low m (u+v) ↔ ∃ x ∈ low m u, ∃ y ∈ low m v, x+y = z := by
  constructor
  · intro hz
    have h1 := (in_low _).mp hz
    let l := min z.val u
    have l₁ : l ≤ u := min_le_right _ _
    have l₂ : l ≤ z.val := min_le_left _ _
    have rem : z.val - l ≤ v := by unfold l; omega
    refine ⟨↑l, (low_cast _ (by omega)).mpr l₁, ↑(z.val-l),
      (low_cast _ (by omega)).mpr rem,?_⟩
    rw [← Nat.cast_add, Nat.add_sub_of_le l₂, ZMod.natCast_zmod_val]
  · rintro ⟨x,hx,y,hy,rfl⟩
    have h1 := (in_low _).mp hx
    have h2 := (in_low _).mp hy
    rw [in_low,ZMod.val_add_of_lt (by omega)]
    omega

lemma low_erosion {u v : ℕ} (h : u + v + 1 < m) (z : ZMod m) :
    (∀ y ∈ low m v, z+y ∈ low m (u+v)) ↔ z ∈ low m u := by
  constructor
  · intro hs
    have h0 := hs 0 (low_zero _ _)
    rw [add_zero,in_low] at h0
    rw [in_low]
    by_contra! hbad
    let i := u + v + 1 - z.val
    have hi : i ≤ v := by unfold i;omega
    have hsum := hs (i:ZMod m) ((low_cast i (by omega)).mpr hi)
    have hval : (i : ZMod m).val = i := ZMod.val_natCast_of_lt (by omega)
    rw [in_low,ZMod.val_add_of_lt (by rw [hval];unfold i;omega),hval] at hsum
    unfold i at hsum
    omega
  · intro hx y hy
    exact (split_low (by omega) _).mpr ⟨z,hx,y,hy,rfl⟩

/-- An interval admitting an extra point after its last element is aperiodic. -/
lemma low_period (hw : w + 1 < m) (z : ZMod m) (h : blocks (low m w) z) : z = 0 := by
  have hh := (low_erosion (u:=0) (v:=w) (by omega) z).mp (by simpa [blocks] using h)
  simpa [in_low] using hh

def high (m a b : ℕ) : Finset (ZMod m) :=
  (range (b-1)).image fun j => (↑(a*j) : ZMod m)

def slots (a b : ℕ) : Finset (ℕ × ℕ) := (range (a-1)) ×ˢ (range (b-1))

def box (m a b : ℕ) : Finset (ZMod m) :=
  (slots a b).image fun p => (↑(a*p.2+p.1) : ZMod m)

/-- Only these inequalities are needed to place the rectangle. -/
structure Fits (m a b : ℕ) : Prop where
  ha : 3 ≤ a
  hb : 3 ≤ b
  hab : a*b ≤ m

namespace Fits

variable (H : Fits m a b)
include H

omit [NeZero m] in
lemma coord_lt {i j : ℕ} (hi : i ≤ a-1) (hj : j ≤ b-1) :
    a*j+i < m := by
  have ha := H.ha
  have hb := H.hb
  have hh := H.hab
  have h := Nat.mul_le_mul_left a (show j+1 ≤ b by omega)
  rw [Nat.mul_succ] at h
  omega

omit [NeZero m] in
lemma short {i j : ℕ} (hi : i ≤ a-2) (hj : j ≤ b-2) :
    a*j+i+2 < m := by
  have ha := H.ha
  have hb := H.hb
  have hh := H.hab
  have h := Nat.mul_le_mul_left a (show j+2 ≤ b by omega)
  rw [Nat.mul_add,Nat.mul_two] at h
  omega

lemma mem_box (x : ZMod m) :
    x ∈ box m a b ↔ ∃ i ≤ a-2, ∃ j ≤ b-2, x.val = a*j+i := by
  have ha := H.ha
  have hb := H.hb
  unfold box slots
  simp only [mem_image, Prod.exists,mem_product,mem_range]
  constructor
  · rintro ⟨i,j,⟨hi,hj⟩,rfl⟩
    exact ⟨i,by omega,j,by omega,ZMod.val_natCast_of_lt (H.coord_lt (by omega) (by omega))⟩
  · rintro ⟨i,hi,j,hj,he⟩
    exact ⟨i,j,⟨by omega,by omega⟩,by rw [← he,ZMod.natCast_zmod_val]⟩

lemma mem_high (z : ZMod m) :
    z ∈ high m a b ↔ ∃ j ≤ b-2, z.val = a*j := by
  have hb := H.hb
  unfold high
  simp only [mem_image,mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j,by omega,ZMod.val_natCast_of_lt (H.coord_lt (i:=0) (by omega) (by omega))⟩
  · rintro ⟨j,hj,he⟩
    exact ⟨j,by omega,by rw [← he,ZMod.natCast_zmod_val]⟩

lemma factor (z : ZMod m) :
    z ∈ box m a b ↔ ∃ x ∈ low m (a-2), ∃ y ∈ high m a b, x+y=z := by
  rw [H.mem_box]
  constructor
  · rintro ⟨i,hi,j,hj,hv⟩
    have := H.coord_lt (show i ≤ a-1 by omega) (show j ≤ b-1 by omega)
    refine ⟨(i:ZMod m), (low_cast _ (by omega)).mpr hi, (↑(a*j):ZMod m),
      (H.mem_high _).mpr ⟨j,hj,ZMod.val_natCast_of_lt (by omega)⟩,?_⟩
    rw [add_comm,← Nat.cast_add, ← hv,ZMod.natCast_zmod_val]
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨j,hj,hv⟩ := (H.mem_high _).mp hy
    have hu := (in_low _).mp hx
    have := H.short hu hj
    refine ⟨x.val,hu,j,hj,?_⟩
    rw [ZMod.val_add_of_lt (by omega)]
    omega

lemma inside (z : ZMod m) (hz : z ∈ box m a b) : z.val + 2 < m := by
  obtain ⟨i,hi,j,hj,he⟩ := (H.mem_box z).mp hz
  rw [he]
  exact H.short hi hj

lemma high_zero : (0 : ZMod m) ∈ high m a b :=
  (H.mem_high _).mpr ⟨0, Nat.zero_le _, by simp⟩

lemma box_zero : (0 : ZMod m) ∈ box m a b :=
  (H.mem_box _).mpr ⟨0,Nat.zero_le _,0,Nat.zero_le _,by simp⟩

omit [NeZero m] in
lemma a_lt : a < m := by
  have hb := H.hb
  simpa using H.coord_lt (i:=0) (j:=1) (by omega) (by omega)

lemma high_gen : (↑a : ZMod m) ∈ high m a b := by
  have hb := H.hb
  exact (H.mem_high _).mpr ⟨1,by omega,by rw [ZMod.val_natCast_of_lt H.a_lt,Nat.mul_one]⟩

omit [NeZero m] in
lemma digits {i j x y : ℕ} (hi : i < a) (hx : x < a)
    (h : a*j+i = a*y+x) : i = x ∧ j = y := by
  have u := congrArg (fun z => z % a) h
  simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hx] at u
  subst x
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by have := H.ha; omega) (Nat.add_right_cancel h)⟩

omit [NeZero m] in
lemma card_high : (high m a b).card = b-1 := by
  have ha := H.ha
  have hb := H.hb
  rw [high,card_image_of_injOn _,card_range]
  intro i hi j hj he
  have h₀ := mem_range.mp hi
  have h₁ := mem_range.mp hj
  have k := congrArg ZMod.val he
  change (↑(a*i) : ZMod m).val = (↑(a*j) : ZMod m).val at k
  have hi' : a*i < m := H.coord_lt (i:=0) (j:=i) (by omega) (by omega)
  have hj' : a*j < m := H.coord_lt (i:=0) (j:=j) (by omega) (by omega)
  rw [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] at k
  exact Nat.eq_of_mul_eq_mul_left (by omega) k

omit [NeZero m] in
lemma card_box : (box m a b).card = (a-1)*(b-1) := by
  have ha := H.ha
  have hb := H.hb
  rw [box,card_image_of_injOn _]
  · simp [slots]
  rintro ⟨i,j⟩ hij ⟨x,y⟩ hxy he
  simp only [slots,mem_coe,mem_product,mem_range] at hij hxy
  change (↑(a*j+i) : ZMod m) = (↑(a*y+x) : ZMod m) at he
  have w := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (H.coord_lt (by omega) (by omega)),
    ZMod.val_natCast_of_lt (H.coord_lt (by omega) (by omega))] at w
  obtain ⟨rfl,rfl⟩ := H.digits (by omega) (by omega) w
  rfl

/-- A nonzero low digit runs into the first gap before it fills the low list. -/
lemma erode_low (z : ZMod m) :
    (∀ x ∈ low m (a-2), z+x ∈ box m a b) ↔ z ∈ high m a b := by
  have ha := H.ha
  constructor
  · intro h
    have hz : z ∈ box m a b := by simpa using h 0 (low_zero _ _)
    obtain ⟨i,hi,j,hj,hv⟩ := (H.mem_box z).mp hz
    apply (H.mem_high z).mpr
    refine ⟨j,hj,?_⟩
    by_cases h0 : i=0
    · omega
    let n := a-1-i
    have hsmall : n ≤ a-2 := by unfold n; omega
    have hlt := H.a_lt
    have he : (n : ZMod m).val = n := ZMod.val_natCast_of_lt (by omega)
    have hgap := H.coord_lt (i:=a-1) (j:=j) le_rfl (by omega)
    have hsum : z.val+(n : ZMod m).val = a*j+(a-1) := by rw [he]; unfold n; omega
    obtain ⟨x,hx,y,hy,eq⟩ := (H.mem_box _).mp
      (h (↑n) ((low_cast n (by omega)).mpr hsmall))
    rw [ZMod.val_add_of_lt (by omega),hsum] at eq
    have := (H.digits (by omega) (by omega) eq).1
    omega
  · intro h x hx
    exact (H.factor _).mpr ⟨_,hx,_,h,add_comm _ _⟩

/-- A nonzero high digit can be moved into the first excluded high block
without wrapping around the modulus, independent of any gcd assumption. -/
lemma erode_high (z : ZMod m) :
    (∀ y ∈ high m a b, z+y ∈ box m a b) ↔ z ∈ low m (a-2) := by
  have ha := H.ha
  have hb := H.hb
  constructor
  · intro h
    have hz : z ∈ box m a b := by simpa using h 0 H.high_zero
    obtain ⟨i,hi,j,hj,hv⟩ := (H.mem_box z).mp hz
    apply (in_low z).mpr
    by_cases h0 : j=0
    · subst j; simpa [hv] using hi
    let n := b-1-j
    have hsmall : n ≤ b-2 := by unfold n; omega
    have hlt := H.coord_lt (i:=0) (j:=n) (by omega) (by omega)
    have he : (↑(a*n) : ZMod m).val = a*n := ZMod.val_natCast_of_lt hlt
    have hgap := H.coord_lt (i:=i) (j:=b-1) (by omega) le_rfl
    have hsum : z.val+(↑(a*n) : ZMod m).val = a*(b-1)+i := by
      rw [he,hv,add_right_comm,← Nat.mul_add,show j+n=b-1 by unfold n;omega]
    obtain ⟨x,hx,y,hy,eq⟩ := (H.mem_box _).mp
      (h (↑(a*n)) ((H.mem_high _).mpr ⟨_,hsmall,he⟩))
    rw [ZMod.val_add_of_lt (by omega),hsum] at eq
    have := (H.digits (by omega) (by omega) eq).2
    omega
  · intro h y hy
    exact (H.factor _).mpr ⟨_,h,_,hy,rfl⟩

lemma aperiodic (z : ZMod m) (h : blocks (box m a b) z) : z=0 := by
  have h₁ := (H.erode_low z).mp (fun x hx =>
    h x ((H.factor x).mpr ⟨x,hx,0,H.high_zero,add_zero x⟩))
  have h₂ := (H.erode_high z).mp (fun y hy =>
    h y ((H.factor y).mpr ⟨0,low_zero _ _,y,hy,zero_add y⟩))
  obtain ⟨j,hj,hv⟩ := (H.mem_high _).mp h₁
  have hl := (in_low _).mp h₂
  have ha := H.ha
  rw [← ZMod.val_eq_zero]
  by_cases hu : j=0
  · simp [hv,hu]
  have hmul := Nat.mul_le_mul_left a (show 1 ≤ j by omega)
  rw [Nat.mul_one] at hmul
  omega

end Fits

/-- Lemma 6. The one-sided period test implies the stabilizer statement. -/
theorem lemma6 (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hab : a*b ≤ m) :
    (∀ z : ZMod m, blocks (box m a b) z → z=0) ∧
    (∀ z : ZMod m, (∀ x ∈ low m (a-2), z+x ∈ box m a b) ↔ z ∈ high m a b) ∧
    (∀ z : ZMod m, (∀ y ∈ high m a b, z+y ∈ box m a b) ↔ z ∈ low m (a-2)) ∧
    (∀ z : ZMod m, (∃ s ∈ box m a b, ∃ c ∈ finalRow (-1) (box m a b), s+c = z) ↔ z ≠ -1) := by
  have h : Fits m a b := ⟨ha,hb,hab⟩
  exact ⟨h.aperiodic,h.erode_low,h.erode_high,final_sum h.aperiodic _⟩

end Primrose.Cyclic
