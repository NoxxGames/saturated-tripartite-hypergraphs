module

public import PruneGame

@[expose] public section

namespace Primrose.Pruning
open Finset

variable {r : ℕ} {g : T r}

lemma even_shape (hr : 0 < r) {d : Triple r} (hd : raw g d) (he : evenPair d) :
    ∃ (x : Option (Reg r)) (y z : I r), d = (.inr x,ev y,ev z) := by
  rcases d with ⟨x,(i|i),(j|j)⟩ <;> simp [evenPair,cy,sz] at he
  rcases x with a|a
  · change raw g (ox a,ev i,ev j) at hd
    rw [raw_odd hr] at hd
    simp [ev,sz,cy] at hd
  · exact ⟨a,i,j,rfl⟩

variable {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

def Solution (g : T r) (w : Triple r → K) : Prop :=
  UnitMargins id w ∧ (∀ d, 0 ≤ w d) ∧ ∀ d, w d ≠ 0 → raw g d

def Necessary (K : Type) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (g : T r) (d : Triple r) : Prop :=
  raw g d ∧ ∀ w : Triple r → K, Solution g w → w d = 0

lemma forced (hr : 0 < r) {w : Triple r → K} (hw : Solution g w)
    {d : Triple r} (he : evenPair d) : w d = 0 := by
  let p := prices g (-1:K) 1 0 0 0
  have h₂ (s : Triple r) (hs : raw g s) (h : evenPair s) : cost p s = 2 := by
    obtain ⟨(_|x),i,j,rfl⟩ := even_shape hr hs h <;>
      simp [p,cost,X,Y,Z,prices,ev] <;> ring
  have hz (s : Triple r) (hs : raw g s) (h : ¬evenPair s) : cost p s = 0 := by
    obtain ⟨e,rfl⟩ := (retained_iff hr g s).mp ⟨hs,h⟩
    exact (retained_normal_form hr g p).mpr
      ⟨-1,1,0,by simp [p]⟩ e
  have hnon (s : Triple r) (_ : s ∈ univ) : 0 ≤ w s * cost p s := by
    by_cases hs : w s = 0
    · simp [hs]
    have h := hw.2.2 s hs
    by_cases he : evenPair s
    · rw [h₂ s h he]
      exact mul_nonneg (hw.2.1 s) (by norm_num)
    · rw [hz s h he,mul_zero]
  have ht : (∑ s, w s * cost p s) = 0 := by
    have e := (test_unit _ _).mp hw.1 p
    exact e.trans (by simp [p,sum_prices hr,-Fintype.sum_sum_type])
  have hh := (sum_eq_zero_iff_of_nonneg hnon).mp ht d (mem_univ d)
  by_contra hn
  rw [h₂ d (hw.2.2 _ hn) he] at hh
  exact (mul_ne_zero hn (by norm_num : (2:K) ≠ 0)) hh

theorem necessarily_zero (hr : 0 < r) {w : Edge r → K} (hw : UnitMargins (edge g) w)
    (hp : ∀ e, 0 < w e) (d : Triple r) : Necessary K g d ↔ raw g d ∧ evenPair d := by
  refine ⟨fun ⟨hm,h⟩ => ⟨hm,?_⟩,fun ⟨hm,he⟩ => ⟨hm,fun _ hu => forced hr hu he⟩⟩
  by_contra hn
  obtain ⟨e,rfl⟩ := (retained_iff hr g d).mp ⟨hm,hn⟩
  have hz := h (padded g w) (by
    refine ⟨padded_unit hr hw,?_,?_⟩
    · intro s
      by_cases hs : ∃ i, edge g i = s
      · obtain ⟨i,rfl⟩ := hs
        rw [padded_apply hr]
        exact (hp i).le
      · rw [padded_out _ _ _ hs]
    · intro s ht
      by_cases hs : ∃ i, edge g i = s
      · obtain ⟨i,rfl⟩ := hs
        exact (kept_edge hr g i).1
      · exact (ht (padded_out _ _ _ hs)).elim)
  rw [padded_apply hr] at hz
  exact (hp e).ne' hz

lemma necessarily_zero_rat (hr : 0 < r) (hg : Valid g) (d : Triple r) :
    Necessary ℚ g d ↔ raw g d ∧ evenPair d := by
  obtain ⟨w,hw,hp⟩ := strict_solution hr hg
  exact necessarily_zero hr hw hp d

lemma removed_identity (hr : 0 < r) (g : T r) :
    raw g (B r,ev (Fin.last r),ev 0) ∧ evenPair (B r,ev (Fin.last r),ev 0) := by
  rw [raw_B hr]
  refine ⟨Or.inr ?_,rfl,rfl⟩
  simp only [ev,sz,cy,out_eq,win,Fin.val_zero,Nat.cast_zero,zero_sub,Fin.val_last]
  rw [← two_mul (r:T r),two_r]

theorem residual_not_strict (hr : 0 < r) (g : T r) :
    ¬ fractional true (base g) (allow g) (rows r) (cols r) (syms r) := by
  rintro ⟨w,h,hs⟩
  have hw : Solution g (read w) := by
    refine ⟨(sums_iff hr w).mp hs,?_,?_⟩
    · intro d
      obtain ⟨hx,hy,hz⟩ := lived hr d
      exact (h _ hx _ hy _ hz).1
    · intro d
      obtain ⟨hx,hy,hz⟩ := lived hr d
      exact (h _ hx _ hy _ hz).2.1
  obtain ⟨ha,he⟩ := removed_identity hr g
  obtain ⟨hx,hy,hz⟩ := lived hr (B r,ev (Fin.last r),ev 0)
  exact ((h _ hx _ hy _ hz).2.2 rfl ha).ne' (forced hr hw he)

def Perfect (g : T r) : Prop :=
  ∃ y z : Row r ≃ Side r, ∀ x, kept g (rx x) (cy (y x)) (sz (z x))

theorem no_perfect (hr : 0 < r) (hg : Valid g) : ¬ Perfect g := by
  rintro ⟨y,z,h⟩
  let p := prices g 0 0 0 (-1:T r) (AddMonoidHom.id _)
  let f := fun x => cost p (x,y x,z x)
  have hsum : ∑ x, f x = g := by
    have hy := Equiv.sum_comp y (fun i => p (Y i))
    have hz := Equiv.sum_comp z (fun i => p (Z i))
    have he : ∑ v, p v = g := by rw [sum_prices hr]; simp
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type (fun v : Side r ⊕ Side r => p (.inr v))] at he
    simp only [f,cost,sum_add_distrib,hy,hz,add_assoc]
    exact he
  have ho (x : Row r) (hx : x ≠ B r) : f x = 0 := by
    obtain ⟨e,he⟩ := (retained_iff hr g (x,y x,z x)).mp (h x)
    unfold f
    rw [← he]
    rcases e with e | (b|b)
    · exact prices_core ..
    · exact (hx (congrArg Prod.fst he).symm).elim
    · exact (hx (congrArg Prod.fst he).symm).elim
  rw [sum_eq_single (B r) (fun x _ hx => ho x hx) (by simp)] at hsum
  obtain ⟨e,he⟩ := (retained_iff hr g (B r,y (B r),z (B r))).mp (h _)
  unfold f at hsum
  rw [← he] at hsum
  rcases e with (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩) | (b|b)
  · simp [edge,core,ox,B] at he
  · simp [edge,core,ox,B] at he
  · simp [edge,core,ex,B] at he
  · exact (miss hr hg).2 (by rw [← hsum]; simp [edge,p,prices_id])
  · have h0 : g = 0 := by rw [← hsum]; simp [edge,p,prices_shift]
    exact (miss hr hg).1 (by rw [h0,neg_zero])



end Primrose.Pruning
