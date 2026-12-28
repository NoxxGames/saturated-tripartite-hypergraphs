module

public import PruneForced

@[expose] public section

/-! Enumerate the forced zeros by diagonal strips in the two windows.
The two-step recurrence for the strip sizes handles both parities. -/
namespace Primrose.Pruning
open Finset

variable {r : ℕ} {g : T r}

def width (r j : ℕ) := 1 + min (2*(j+1)) (2*(r-(j+1)))

lemma width_sum (r : ℕ) : (∑ j : Fin r, width r j.val) = r + r*r/2 := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one => simp [width]
  | more n ih _ =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have ht (j : Fin n) : width (n+2) j.castSucc.succ.val = width n j.val + 2 := by
      simp only [width,Fin.val_succ,Fin.val_castSucc]
      omega
    have hl : width (n+2) (Fin.last n).succ.val = 1 := by simp [width]
    have hf : width (n+2) (0 : Fin (n+2)).val = 3 := by simp only [width,Fin.val_zero]; omega
    simp only [ht,hl,hf,sum_add_distrib,ih,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rw [show (n+2)*(n+2) = n*n + 4*n + 4 by ring]
    omega

def evenRow (j : Fin r) : Row r :=
  if h : j.val < r-1 then ex ⟨j.val,h⟩ else B r

def delta (j : Fin r) : T r := 2*((j.val:T r)+1)

lemma evenRow_inj : Function.Injective (evenRow (r:=r)) := by
  intro i j he
  unfold evenRow at he
  split_ifs at he <;> simp [ex,B] at he <;> exact Fin.ext (by omega)

lemma evenRow_onto (hr : 0 < r) (x : Option (Reg r)) : ∃ j : Fin r, evenRow j = .inr x := by
  cases x with
  | none => exact ⟨⟨r-1,by omega⟩,by simp [evenRow,B]⟩
  | some i =>
    exact ⟨⟨i.val,by omega⟩,by simp [evenRow,i.isLt,ex]⟩

lemma diag_eq (i k : I r) (j : Fin r) :
    out k = delta j + win i ↔ k.val + r = i.val + 2*(j.val+1) := by
  have h : out k = delta j + win i ↔
      ((k.val+r:ℕ):T r) = ((i.val+2*(j.val+1):ℕ):T r) := by
    unfold out delta win
    push_cast
    rw [add_assoc,show 2*((j.val:T r)+1) + (r+i.val) = r+(i.val+2*((j.val:T r)+1)) by ring,
      add_right_inj]
  rw [h,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd]
  constructor
  · intro hd
    have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    omega
  · intro he
    rw [he,sub_self]
    exact dvd_zero _

lemma diag_raw (hr : 0 < r) (g : T r) (j : Fin r) (i k : I r) :
    raw g (evenRow j,ev i,ev k) ↔
      (k.val+r = i.val+2*(j.val+1)) ∨ (evenRow j = B r ∧ i.val = r ∧ k.val = 0) := by
  rw [← diag_eq]
  unfold evenRow
  split
  next h =>
    rw [raw_reg hr]
    simp [sz,cy,ev,ex,B,step,delta]
  next h =>
    have hδ : delta j = -1 := by
      have hj : j.val+1 = r := by omega
      rw [delta,← Nat.cast_succ,show j.val.succ = r from hj,two_r]
    have hi : out k = win i ↔ i.val = r ∧ k.val = 0 := by
      rw [← (ZMod.val_injective (2*r+1)).eq_iff,v_out,v_win]
      split <;> omega
    rw [raw_B hr]
    simp [ev,sz,cy,u,hδ,hi]

abbrev Slot (r : ℕ) := (j : Fin r) × Fin (width r j.val)
abbrev Dropped (r : ℕ) := Option (Slot r)

def leftIndex (j : Fin r) (a : Fin (width r j.val)) : I r :=
  ⟨a.val + (r-2*(j.val+1)), by have h := a.isLt; unfold width at h; omega⟩
def rightIndex (j : Fin r) (a : Fin (width r j.val)) : I r :=
  ⟨a.val + (2*(j.val+1)-r), by have h := a.isLt; unfold width at h; omega⟩

def deleted : Dropped r → Triple r
  | none => (B r,ev (Fin.last r),ev 0)
  | some ⟨j,a⟩ => (evenRow j,ev (leftIndex j a),ev (rightIndex j a))

lemma diag_index (j : Fin r) (a : Fin (width r j.val)) :
    (rightIndex j a).val + r = (leftIndex j a).val + 2*(j.val+1) := by
  simp only [leftIndex,rightIndex]
  omega

lemma deleted_ne (s : Slot r) : deleted (some s) ≠ deleted (none : Dropped r) := by
  obtain ⟨j,a⟩ := s
  intro h
  simp only [deleted,Prod.mk.injEq,ev,Sum.inl.injEq] at h
  have t := diag_index j a
  rw [h.2.1,h.2.2,Fin.val_last,Fin.val_zero] at t
  omega

lemma deleted_inj : Function.Injective (deleted (r:=r)) := by
  rintro (_|⟨i,a⟩) (_|⟨j,b⟩) h
  · rfl
  · exact (deleted_ne _ h.symm).elim
  · exact (deleted_ne _ h).elim
  · simp only [deleted,Prod.mk.injEq,ev,Sum.inl.injEq] at h
    have he := evenRow_inj h.1
    subst j
    have had := congrArg Fin.val h.2.1
    simp only [leftIndex,add_left_inj] at had
    rw [Fin.ext had]

theorem deleted_iff (hr : 0 < r) (g : T r) (d : Triple r) :
    raw g d ∧ evenPair d ↔ ∃ s, deleted s = d := by
  constructor
  · rintro ⟨hd,h⟩
    obtain ⟨x,i,k,rfl⟩ := even_shape hr hd h
    obtain ⟨j,hj⟩ := evenRow_onto hr x
    rw [← hj] at hd ⊢
    rcases (diag_raw hr g j i k).mp hd with he|⟨hb,hi,hk⟩
    · let a : Fin (width r j.val) := ⟨min i.val k.val,by unfold width; omega⟩
      have hi : leftIndex j a = i := Fin.ext (by dsimp [leftIndex,a]; omega)
      have hk : rightIndex j a = k := Fin.ext (by dsimp [rightIndex,a]; omega)
      exact ⟨some ⟨j,a⟩,by rw [deleted,hi,hk]⟩
    · exact ⟨none,by rw [deleted,hb,show i = Fin.last r from Fin.ext hi,
        show k = 0 from Fin.ext hk]⟩
  · rintro ⟨(_|⟨j,a⟩),rfl⟩
    · exact removed_identity hr g
    · exact ⟨(diag_raw hr g j _ _).mpr (.inl (diag_index j a)),rfl,rfl⟩

lemma card_dropped (r : ℕ) : Fintype.card (Dropped r) = 1 + r + r*r/2 := by
  simp only [Dropped,Slot,Fintype.card_option,Fintype.card_sigma,Fintype.card_fin,width_sum]
  omega

open Classical in
noncomputable def zeros (K : Type) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (g : T r) := univ.filter (Necessary K g)

theorem zero_count {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (hr : 0 < r) {w : Edge r → K} (hw : UnitMargins (edge g) w) (hp : ∀ e, 0 < w e) :
    (zeros K g).card = 1 + r + r*r/2 := by
  have he : zeros K g = univ.image deleted := by
    ext d
    simp only [zeros,mem_filter,mem_univ,true_and,necessarily_zero hr hw hp,deleted_iff hr,
      mem_image]
  rw [he,card_image_of_injective _ deleted_inj,card_univ,card_dropped]

theorem zero_count_rat (hr : 0 < r) (hg : Valid g) :
    (zeros ℚ g).card = 1 + r + r*r/2 := by
  obtain ⟨w,hw,hp⟩ := strict_solution hr hg
  exact zero_count hr hw hp


end Primrose.Pruning
