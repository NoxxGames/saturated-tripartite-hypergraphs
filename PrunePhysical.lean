module

public import PruneProjection

@[expose] public section

/-! Proposition 16 also in the unspecialized label coordinates. The table
predicate SignedArray is exactly the witness predicate of Host.signed. -/
namespace Primrose.Pruning
open Finset
variable {r : ℕ} {g : T r}
def onB (w : ArrayZ r) : PairB r → ℤ
  | .inl y => w (0,-1) (1,y) (1,y)
  | .inr y => w (0,-1) (1,y) (1,y-1)

lemma onB_read (w : ArrayZ r) (b : PairB r) : onB w b = read w (face b) := by
  cases b <;> simp [onB,read,face,B,rx,u,od,cy,sz]

lemma write_back (hr : 0 < r) {v : Edge r → ℤ} (hv : UnitMargins (edge g) v) :
    SignedArray g (table g v) ∧ onB (table g v) = projectB r ℤ v := by
  refine ⟨table_signed_array hr hv,?_⟩
  funext b
  rw [onB_read,read_table hr]
  exact padded_apply hr g v (.inr b)

lemma restrict_sum {V : Type} [Fintype V] [DecidableEq V] (J K : Finset V)
    (w : V → V → ℤ) (hw : ∀ j k, w j k ≠ 0 → j ∉ J ∧ k ∉ K) :
    (∑ j ∈ univ \ J, ∑ k ∈ univ \ K, w j k) = ∑ j, ∑ k, w j k := by
  have h (j : V) : (∑ k ∈ univ \ K, w j k) = ∑ k, w j k :=
    sum_subset (subset_univ _) fun k hk hn => by
      by_contra hne; exact hn (mem_sdiff.mpr ⟨hk,(hw j k hne).2⟩)
  simp only [h]
  exact sum_subset (subset_univ _) fun j hj hn => sum_eq_zero fun k _ => by
    by_contra hne; exact hn (mem_sdiff.mpr ⟨hj,(hw j k hne).1⟩)

lemma read_back (hr : 0 < r) {w : ArrayZ r} (hw : SignedArray g w) :
    ∃ v, UnitMargins (edge g) v ∧ projectB r ℤ v = onB w := by
  obtain ⟨hs,hx,hy,hz⟩ := hw
  have ht : Sums w := by
    refine ⟨?_,?_,?_⟩
    · intro x h
      rw [restrict_sum _ _ _ (fun y z hn =>
        ⟨(hs x y z hn).2.1,(hs x y z hn).2.2.1⟩),hx,ite_eq_right (mem_sdiff.mp h).2]
    · intro y h
      rw [restrict_sum _ _ _ (fun x z hn =>
        ⟨(hs x y z hn).1,(hs x y z hn).2.2.1⟩),hy,ite_eq_right (mem_sdiff.mp h).2]
    · intro z h
      rw [restrict_sum _ _ _ (fun x y hn =>
        ⟨(hs x y z hn).1,(hs x y z hn).2.1⟩),hz,ite_eq_right (mem_sdiff.mp h).2]
  let v := fun e => read w (edge g e)
  refine ⟨v,?_,funext (fun b => (onB_read w b).symm)⟩
  have hu := (test_unit _ _).mp ((sums_iff hr _).mp ht)
  apply (test_unit _ _).mpr
  intro p
  rw [← hu p,← sum_subset (subset_univ (univ.image (edge g))),sum_image (edge_inj hr g).injOn]
  · rfl
  · intro d _ hn
    have h : read w d = 0 := by
      by_contra he
      have hk := (hs _ _ _ he).2.2.2
      obtain ⟨e,h⟩ := (retained_iff hr g d).mp hk
      exact hn (mem_image.mpr ⟨e,mem_univ _,h⟩)
    rw [h,zero_mul]

theorem physical_extension (hr : 0 < r) (g : T r) (b : PairB r → ℤ) :
    (∃ w, SignedArray g w ∧ onB w = b) ↔
      (∑ e, b e) = 1 ∧ ((subtotal b : ℤ) : T r) = -g := by
  rw [← signed_extension hr g,← project_iff]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact read_back hr hw
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,write_back hr hv⟩

theorem physical_minimum (hr : 0 < r) (hg : Valid g) :
    IsLeast {n : ℤ | ∃ w, SignedArray g w ∧ negative (onB w) = n}
      (max 1 ((r/2:ℕ):ℤ)) ∧
    ∃ w, SignedArray g w ∧ negative (onB w) = minimum r ∧ ∀ i, |onB w i| ≤ 1 := by
  obtain ⟨v,hv,hm,hp⟩ := mass_attained hr hg
  obtain ⟨hw,he⟩ := write_back hr hv
  refine ⟨⟨⟨_,hw,by rw [he]; exact hm⟩,?_⟩,_,hw,by rw [he]; exact hm,by rw [he]; exact hp⟩
  rintro n ⟨a,ha,rfl⟩
  obtain ⟨z,hz,hb⟩ := read_back hr ha
  rw [← hb]
  exact mass_lower hr hg z hz



end Primrose.Pruning
