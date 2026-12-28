module

public import PruneStrict

@[expose] public section

/-! Relate the sparse edge vectors to the exact physical table used in
Host.test, with zeros at erased vertices and missing triples. -/
namespace Primrose.Pruning
open Finset

variable {r : ℕ} {g : T r} {K : Type} [CommRing K]

noncomputable def padded (g : T r) (w : Edge r → K) : Triple r → K :=
  Function.extend (edge g) w 0

lemma padded_apply (hr : 0 < r) (g : T r) (w : Edge r → K) (e : Edge r) :
    padded g w (edge g e) = w e := (edge_inj hr g).extend_apply _ _ _

lemma padded_out (g : T r) (w : Edge r → K) (d : Triple r) (h : ¬ ∃ e, edge g e = d) :
    padded g w d = 0 := Function.extend_apply' w (0 : Triple r → K) d h

lemma padded_unit (hr : 0 < r) {w : Edge r → K} (hw : UnitMargins (edge g) w) :
    UnitMargins id (padded g w) := by
  rw [test_unit] at hw ⊢
  intro p
  rw [← hw p]
  have hsub := subset_univ (univ.image (edge g))
  rw [← sum_subset hsub, sum_image (edge_inj hr g).injOn]
  · exact sum_congr rfl fun e _ => by rw [padded_apply hr,id]
  · intro d _ hd
    rw [padded_out _ _ d (by rintro ⟨e,rfl⟩; exact hd (mem_image_of_mem _ (mem_univ _))),
      zero_mul]

lemma triple_unit (w : Triple r → K) :
    UnitMargins id w ↔
    (∀ x, (∑ y, ∑ z, w (x,y,z)) = 1) ∧
    (∀ y, (∑ x, ∑ z, w (x,y,z)) = 1) ∧
    (∀ z, (∑ x, ∑ y, w (x,y,z)) = 1) := by
  have hx (x : Row r) : inc K id w (X x) = ∑ y, ∑ z, w (x,y,z) := by
    simp only [inc_apply,Fintype.sum_prod_type,id,column,atom,X,Y,Z,Pi.add_apply,Pi.single_apply,
      Sum.inl.injEq,Sum.inl_ne_inr,ite_false,add_zero,mul_ite,mul_zero,mul_one]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [sum_comm]; simp only [sum_ite_eq,mem_univ,ite_true]
  have hy (y : Side r) : inc K id w (Y y) = ∑ x, ∑ z, w (x,y,z) := by
    simp only [inc_apply,Fintype.sum_prod_type,id,column,atom,X,Y,Z,Pi.add_apply,Pi.single_apply,
      Sum.inr.injEq,Sum.inl.injEq,Sum.inr_ne_inl,Sum.inl_ne_inr,ite_false,add_zero,zero_add,
      mul_ite,mul_zero,mul_one]
    exact sum_congr rfl fun x _ => by rw [sum_comm]; simp only [sum_ite_eq,mem_univ,ite_true]
  have hz (z : Side r) : inc K id w (Z z) = ∑ x, ∑ y, w (x,y,z) := by
    simp only [inc_apply,Fintype.sum_prod_type,id,column,atom,X,Y,Z,Pi.add_apply,Pi.single_apply,
      Sum.inr.injEq,Sum.inr_ne_inl,ite_false,zero_add,mul_ite,mul_zero,mul_one,
      sum_ite_eq,mem_univ,ite_true]
  constructor
  · intro h
    exact ⟨fun x => (hx x).symm.trans (congrFun h _),
      fun y => (hy y).symm.trans (congrFun h _),fun z => (hz z).symm.trans (congrFun h _)⟩
  · rintro ⟨a,b,c⟩
    funext v
    rcases v with x|(y|z)
    · exact (hx x).trans (a x)
    · exact (hy y).trans (b y)
    · exact (hz z).trans (c z)

abbrev rows (r : ℕ) : Finset (Label r) := univ \ pins r
abbrev cols (r : ℕ) : Finset (Label r) := univ \ (pins r).image takeY
abbrev syms (r : ℕ) : Finset (Label r) := univ \ (pins r).image takeZ

def Sums (w : Label r → Label r → Label r → K) : Prop :=
  (∀ x ∈ rows r, (∑ y ∈ cols r, ∑ z ∈ syms r, w x y z) = 1) ∧
  (∀ y ∈ cols r, (∑ x ∈ rows r, ∑ z ∈ syms r, w x y z) = 1) ∧
  (∀ z ∈ syms r, (∑ x ∈ rows r, ∑ y ∈ cols r, w x y z) = 1)
def read (w : Label r → Label r → Label r → K) (d : Triple r) :=
  w (rx d.1) (cy d.2.1) (sz d.2.2)

lemma sums_iff (hr : 0 < r) (w : Label r → Label r → Label r → K) :
    Sums w ↔ UnitMargins id (read w) := by
  rw [triple_unit]
  unfold Sums rows cols syms
  rw [survivedX hr,survivedY,survivedZ]
  simp only [forall_mem_image,mem_univ,forall_const,sum_image (rx_inj hr).injOn,
    sum_image cy_inj.injOn,sum_image sz_inj.injOn,read]

noncomputable def table (g : T r) (w : Edge r → K) (x y z : Label r) : K :=
  Function.extend (Prod.map rx (Prod.map cy sz)) (padded g w) 0 (x,y,z)

lemma read_table (hr : 0 < r) (g : T r) (w : Edge r → K) :
    read (table g w) = padded g w := by
  funext d
  exact ((rx_inj hr).prodMap (cy_inj.prodMap sz_inj)).extend_apply _ _ d

lemma lived (hr : 0 < r) (d : Triple r) :
    rx d.1 ∈ rows r ∧ cy d.2.1 ∈ cols r ∧ sz d.2.2 ∈ syms r := by
  unfold rows cols syms
  rw [survivedX hr,survivedY,survivedZ]
  exact ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _),
    mem_image_of_mem _ (mem_univ _)⟩

lemma table_support (hr : 0 < r) (g : T r) (w : Edge r → K) (x y z : Label r)
    (hn : table g w x y z ≠ 0) : x ∈ rows r ∧ y ∈ cols r ∧ z ∈ syms r ∧ kept g x y z := by
  have h : ∃ d, Prod.map rx (Prod.map cy sz) d = (x,y,z) := by
    by_contra he
    exact hn (Function.extend_apply' (padded g w) (fun _ => (0:K)) _ he)
  obtain ⟨⟨a,b,c⟩,h⟩ := h
  simp only [Prod.map_apply,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  obtain ⟨ha,hb,hc⟩ := lived hr (a,b,c)
  refine ⟨ha,hb,hc,(retained_iff hr g (a,b,c)).mpr ?_⟩
  by_contra hne
  change read (table g w) (a,b,c) ≠ 0 at hn
  rw [read_table hr] at hn
  exact hn (padded_out g w _ hne)

lemma table_sums (hr : 0 < r) {w : Edge r → K} (hw : UnitMargins (edge g) w) :
    Sums (table g w) := by
  rw [sums_iff hr,read_table hr]
  exact padded_unit hr hw

lemma strict_table (hr : 0 < r) (hg : Valid g) :
    Host.fractional true (kept g) (rows r) (cols r) (syms r) := by
  obtain ⟨w,hw,hpos⟩ := strict_solution hr hg
  refine ⟨table g w,?_,table_sums hr hw⟩
  intro x hx y hy z hz
  unfold rows at hx
  unfold cols at hy
  unfold syms at hz
  rw [survivedX hr] at hx
  rw [survivedY] at hy
  rw [survivedZ] at hz
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  obtain ⟨c,_,rfl⟩ := mem_image.mp hz
  have h := congrFun (read_table hr g w) (a,b,c)
  change table g w (rx a) (cy b) (sz c) = _ at h
  rw [h]
  by_cases he : ∃ e, edge g e = (a,b,c)
  · have hk := (retained_iff hr g _).mpr he
    obtain ⟨e,he⟩ := he
    have hpos' : 0 < padded g w (a,b,c) := by rw [← he,padded_apply hr]; exact hpos e
    exact ⟨hpos'.le,fun _ => hk,fun _ _ => hpos'⟩
  · rw [padded_out _ _ _ he]
    exact ⟨le_rfl,fun h => (h rfl).elim,fun _ hk => (he ((retained_iff hr g _).mp hk)).elim⟩

end Primrose.Pruning
