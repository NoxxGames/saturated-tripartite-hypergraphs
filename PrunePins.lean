module

public import PruneOriginal

@[expose] public section

/-! Exact original labels, pin maps and surviving vertex sets. -/
namespace Primrose.Pruning
open Finset Ten

variable {r : ℕ}

def px (j : Fin r) : Label r := (0,((2*r-1-2*j.val:ℕ) : T r))
def py (j : Fin r) : Label r := (0,j.val)
def pz (j : Fin r) : Label r := (0,((2*r-1-j.val:ℕ) : T r))
def pins (r : ℕ) := univ.image (px (r:=r))
def index (x : Label r) := (2*r-1-x.2.val)/2
def takeY (x : Label r) : Label r := (0,index x)
def takeZ (x : Label r) : Label r := (0,((2*r-1-index x:ℕ) : T r))

def rx : Row r → Label r
  | .inl none => 0
  | .inl (some z) => (1,z)
  | .inr none => -u r
  | .inr (some i) => (0,step i)
def cy : Side r → Label r
  | .inl i => (0,win i)
  | .inr y => (1,y)
def sz : Side r → Label r
  | .inl i => (0,out i)
  | .inr z => (1,z)

lemma v_step (i : Reg r) : (step i).val = 2*(i.val+1) := by
  have h : 2*(i.val+1) < 2*r+1 := by omega
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,step] using
    ZMod.val_natCast_of_lt h

lemma v_win (i : I r) : (win i).val = r + i.val := by
  have h : r + i.val < 2*r+1 := by omega
  simpa only [Nat.cast_add,win] using ZMod.val_natCast_of_lt h

lemma v_out (i : I r) : (out i).val = if i.val = 0 then 2*r else i.val-1 := by
  rw [out_eq]
  split
  next h =>
    rw [h,Nat.cast_zero,zero_sub,← two_r,show 2*(r:T r) = ((2*r:ℕ):T r) by push_cast; rfl,
      ZMod.val_natCast_of_lt (by omega)]
  next h =>
    rw [← Nat.cast_one (R:=T r),← Nat.cast_sub (by omega),ZMod.val_natCast_of_lt (by omega)]

lemma v_px (j : Fin r) : (px j).2.val = 2*r-1-2*j.val :=
  ZMod.val_natCast_of_lt (by omega)
lemma v_py (j : Fin r) : (py j).2.val = j.val :=
  ZMod.val_natCast_of_lt (by omega)
lemma v_pz (j : Fin r) : (pz j).2.val = 2*r-1-j.val :=
  ZMod.val_natCast_of_lt (by omega)
lemma v_B (r : ℕ) : (-u r).2.val = 2*r := by
  change (-1:T r).val = _
  rw [← two_r,show 2*(r:T r) = ((2*r:ℕ):T r) by push_cast; rfl,
    ZMod.val_natCast_of_lt (by omega)]

lemma px_inj : Function.Injective (px (r:=r)) := by
  intro i j h
  have ht := congrArg (fun x : Label r => x.2.val) h
  simp only [v_px] at ht
  exact Fin.ext (by omega)
lemma py_inj : Function.Injective (py (r:=r)) := by
  intro i j h
  have ht := congrArg (fun x : Label r => x.2.val) h
  simp only [v_py] at ht
  exact Fin.ext ht
lemma pz_inj : Function.Injective (pz (r:=r)) := by
  intro i j h
  have ht := congrArg (fun x : Label r => x.2.val) h
  simp only [v_pz] at ht
  exact Fin.ext (by omega)

lemma px_ne (j : Fin r) : px j ≠ 0 := by
  intro h
  have he := v_px j
  rw [h,Prod.snd_zero,ZMod.val_zero] at he
  omega

lemma take_py (j : Fin r) : takeY (px j) = py j := by
  have h : index (px j) = j.val := by rw [index,v_px]; omega
  rw [takeY,h]
  rfl
lemma take_pz (j : Fin r) : takeZ (px j) = pz j := by
  have h : index (px j) = j.val := by rw [index,v_px]; omega
  rw [takeZ,h]
  rfl

lemma image_py (r : ℕ) : (pins r).image takeY = univ.image py := by
  rw [pins,image_image]
  simp only [Function.comp_def,take_py]
lemma image_pz (r : ℕ) : (pins r).image takeZ = univ.image pz := by
  rw [pins,image_image]
  simp only [Function.comp_def,take_pz]
lemma card_pins (r : ℕ) : (pins r).card = r := by
  rw [pins,card_image_of_injective _ px_inj,card_univ,Fintype.card_fin]

lemma pin_neutral (g : T r) (x : Label r) (hx : x ∈ pins r) :
    offset (base g) x (takeY x) (takeZ x) = 0 := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  rw [take_py,take_pz,offset,base_nonzero _ (px_ne j),sub_eq_zero,sub_eq_iff_eq_add]
  have h : 2*r-1-j.val = (2*r-1-2*j.val) + j.val := by omega
  simp [pz,py,px,h]

lemma pin_legal (hr : 0 < r) {g : T r} (hg : Valid g) :
    legal (base g) (allow g) (pins r) takeY takeZ := by
  refine ⟨?_,?_,fun x hx => by rw [pin_neutral _ x hx]; exact allow_zero hr hg x⟩
  · intro x hx y hy h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [take_py,take_py] at h
    rw [py_inj h]
  · intro x hx y hy h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [take_pz,take_pz] at h
    rw [pz_inj h]

lemma rx_inj (hr : 0 < r) : Function.Injective (rx (r:=r)) := by
  have hb : (-1:T r).val = 2*r := v_B r
  rintro ((_ | a) | (_ | a)) ((_ | b) | (_ | b)) <;>
    simp [rx,u,Prod.ext_iff,one_ne hr] <;> intro h <;>
    have hh := congrArg ZMod.val h <;>
    simp only [v_step,hb,ZMod.val_zero] at hh <;> first | omega | exact Fin.ext (by omega)

lemma cy_inj : Function.Injective (cy (r:=r)) := by
  rintro (a|a) (b|b) <;> simp [cy,win_inj.eq_iff]
lemma sz_inj : Function.Injective (sz (r:=r)) := by
  rintro (a|a) (b|b) <;> simp [sz,out_inj.eq_iff]

lemma partition {D : Type} [Fintype D] {f : D → Label r} {p : Fin r → Label r}
    (hn : Fintype.card D = 3*r+2) (hf : Function.Injective f)
    (hp : Function.Injective p) (hd : ∀ x i, f x ≠ p i) :
    univ \ univ.image p = univ.image f := by
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rintro he
    obtain ⟨i,_,hi⟩ := mem_image.mp he
    exact hd a i hi.symm
  rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ hp,
    card_image_of_injective _ hf,card_univ,card_univ,card_univ,hn,Fintype.card_fin]
  simp only [Label,Fintype.card_prod,ZMod.card]
  omega

lemma survivedX (hr : 0 < r) : univ \ pins r = univ.image rx := by
  apply partition (card_row hr) (rx_inj hr) px_inj
  rintro ((_ | a) | (_ | a)) i h
  · exact px_ne i h.symm
  · exact one_ne_zero (congrArg Prod.fst h : (1:ZMod 2) = 0)
  · have he := v_B r
    change rx (B r) = _ at h
    rw [← show rx (B r) = -u r by rfl,h,v_px] at he
    omega
  · have he := v_px i
    rw [← h,rx,v_step] at he
    omega

lemma survivedY (r : ℕ) : univ \ (pins r).image takeY = univ.image cy := by
  rw [image_py]
  apply partition (card_side r) cy_inj py_inj
  rintro (a|a) i h
  · have he := v_py i
    rw [← h,cy,v_win] at he
    omega
  · exact one_ne_zero (congrArg Prod.fst h : (1:ZMod 2) = 0)

lemma survivedZ (r : ℕ) : univ \ (pins r).image takeZ = univ.image sz := by
  rw [image_pz]
  apply partition (card_side r) sz_inj pz_inj
  rintro (a|a) i h
  · have he := v_pz i
    rw [← h,sz,v_out] at he
    split at he <;> omega
  · exact one_ne_zero (congrArg Prod.fst h : (1:ZMod 2) = 0)

end Primrose.Pruning
