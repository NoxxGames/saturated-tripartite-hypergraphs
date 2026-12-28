module

public import Pair

@[expose] public section

/-!
Additional check of the arithmetic in v10 Lemma 9, page 13.
This supplement does NOT assume the two maximality identities for its count.
It starts after injective projection modulo the plane has been established.
It checks the 16, 12, 7, 9 and 6 counts without fixing an ambient dimension.
-/
namespace Primrose.Nine
open Finset
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]
variable {A B : Finset V}

def sumset (A B : Finset V) : Finset V := (A ×ˢ B).image (fun p => p.1 + p.2)

def separated (A B : Finset V) : Prop :=
  ∀ b ∈ B, ∀ c ∈ B, b + c ∈ lin A → b = c

omit [Module (ZMod 2) V] in
theorem mem_sumset {u : V} :
    u ∈ sumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, u = a+b := by
  simp only [sumset,mem_image,Prod.exists,mem_product]
  constructor
  · rintro ⟨a,b,⟨ha,hb⟩,he⟩
    exact ⟨a,ha,b,hb,he.symm⟩
  · rintro ⟨a,ha,b,hb,he⟩
    exact ⟨a,b,⟨ha,hb⟩,he.symm⟩

theorem total_in_plane (hb : 0 ∈ B) (b4 : B.card=4) (sep : separated A B)
    (meet : ∃ x : V, x ≠ 0 ∧ x ∈ lin A ∧ x ∈ lin B) :
    (∑ b ∈ B, b) ≠ 0 ∧ (∑ b ∈ B, b) ∈ lin A := by
  obtain ⟨x,hx,hxa,hxb⟩ := meet
  obtain ⟨T,ht,hs⟩ := subset_sum_erase hxb
  have count : (B.erase 0).card = 3 := by rw [card_erase_of_mem hb,b4]
  have ht' : T = B.erase 0 := by
    refine eq_of_subset_of_card_le ht ?_
    by_contra! h
    have into : T ⊆ B := ht.trans (erase_subset _ _)
    by_cases h0 : T.card=0
    · rw [card_eq_zero.mp h0, sum_empty] at hs
      exact hx hs.symm
    by_cases h1 : T.card=1
    · obtain ⟨a,ha⟩ := card_eq_one.mp h1
      have av : a ∈ T := by simp [ha]
      rw [ha,sum_singleton] at hs
      exact (mem_erase.mp (ht av)).1 (sep a (into av) 0 hb (by rw [add_zero,hs];exact hxa))
    obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (show T.card = 2 by omega)
    rw [he,sum_pair hab] at hs
    exact hab (sep a (into (by simp [he])) b (into (by simp [he])) (by rwa [hs]))
  rw [ht', sum_erase _ (f:=fun v => v) rfl] at hs
  rw [hs]
  exact ⟨hx,hxa⟩

/-- Adding the total to a two-point sum gives the sum on its complementary pair. -/
theorem other_pair (b4 : B.card=4) {u v : V} (hu : u ∈ B) (hv : v ∈ B) (ne : u ≠ v) :
    ∃ s t : V, s ∈ B ∧ t ∈ B ∧ s ∉ ({u,v} : Finset V) ∧ t ∉ ({u,v} : Finset V) ∧
      s ≠ t ∧ s+t = (∑ b ∈ B,b)+(u+v) := by
  have sub : ({u,v} : Finset V) ⊆ B := insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hv⟩
  have card : (B \ {u,v}).card = 2 := by rw [card_sdiff_of_subset sub,b4,card_pair ne]
  obtain ⟨s,t,hst,he⟩ := card_eq_two.mp card
  have hs := mem_sdiff.mp (show s ∈ B \ {u,v} by simp [he])
  have ht := mem_sdiff.mp (show t ∈ B \ {u,v} by simp [he])
  refine ⟨s,t,hs.1,ht.1,hs.2,ht.2,hst,?_⟩
  have g := sum_sdiff_eq_sub (f := fun z => z) sub
  rw [he,sum_pair hst,sum_pair ne,ZModModule.sub_eq_add] at g
  exact g

/-- Partition B+B into disjoint parts of sizes four and three. -/
theorem doubles (hb : 0 ∈ B) (b4 : B.card=4) (sep : separated A B)
    {x : V} (hxe : x = ∑ b ∈ B,b) (hx : x ≠ 0) (hxA : x ∈ lin A) :
    (sumset B B = B ∪ (B.erase 0).image (fun v => x+v)) ∧
    (sumset B B).card = 7 := by
  have part : sumset B B = B ∪ (B.erase 0).image (fun v => x+v) := by
    ext u
    rw [mem_sumset,mem_union,mem_image]
    constructor
    · rintro ⟨v,hv,w,hw,rfl⟩
      by_cases e : v=w
      · rw [e,ZModModule.add_self];exact Or.inl hb
      by_cases vz : v=0
      · rw [vz,zero_add];exact Or.inl hw
      by_cases wz : w=0
      · rw [wz,add_zero];exact Or.inl hv
      obtain ⟨s,t,hs,ht,hs',ht',hne,he⟩ := other_pair b4 hv hw e
      have hz : (0:V) ∈ ({s,t} : Finset V) := by
        have c : (B \ {v,w}).card = 2 := by
          rw [card_sdiff_of_subset (insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr hw⟩),
            b4,card_pair e]
        have eq : ({s,t} : Finset V) = B \ {v,w} :=
          eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨hs,hs'⟩,
            singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ht,ht'⟩)⟩) (by rw [card_pair hne,c])
        rw [eq]
        exact mem_sdiff.mpr ⟨hb,by simp [Ne.symm vz,Ne.symm wz]⟩
      right
      rw [← hxe] at he
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with es|et
      · subst s
        rw [zero_add] at he
        exact ⟨t,mem_erase.mpr ⟨hne.symm,ht⟩,by rw [he,xcancel]⟩
      · subst t
        rw [add_zero] at he
        exact ⟨s,mem_erase.mpr ⟨hne,hs⟩,by rw [he,xcancel]⟩
    · rintro (hu|⟨z,hz,rfl⟩)
      · exact ⟨u,hu,0,hb,(add_zero _).symm⟩
      obtain ⟨ne,hz⟩ := mem_erase.mp hz
      obtain ⟨s,t,hs,ht,_,_,_,he⟩ := other_pair b4 hz hb ne
      exact ⟨s,hs,t,ht,by simpa [← hxe] using he.symm⟩
  refine ⟨part,?_⟩
  have ds : Disjoint B ((B.erase 0).image (fun v => x+v)) := by
    refine disjoint_left.mpr ?_
    intro a ha h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    have q := sep _ ha _ (mem_erase.mp hz).2 (by rw [xcancel']; exact hxA)
    exact hx (add_right_cancel (q.trans (zero_add z).symm))
  rw [part,card_union_of_disjoint ds,card_image_of_injective _ (fun _ _ e => add_left_cancel e),
    card_erase_of_mem hb,b4]

omit [DecidableEq V] in
theorem unique_pair (sep : separated A B)
    {p q u v : V} (hp : p ∈ lin A) (hq : q ∈ lin A)
    (hu : u ∈ B) (hv : v ∈ B) (he : p+u = q+v) : p=q ∧ u=v := by
  have g : u+v = p+q := by
    calc
      _ = p+(p+u)+v := by rw [xcancel]
      _ = p+q := by rw [he,add_assoc,xcancel']
  have e := sep _ hu _ hv (by rw [g];exact (lin A).add_mem hp hq)
  rw [e] at he
  exact ⟨add_right_cancel he,e⟩

theorem punctured (A B : Finset V) (sep : separated A B) {P : Finset V}
    (hP : ∀ a ∈ P, a ∈ lin A) :
    (sumset P B).card = P.card*B.card := by
  unfold sumset
  rw [card_image_iff.mpr _,card_product]
  intro x hx y hy e
  have h := mem_product.mp hx
  have k := mem_product.mp hy
  exact Prod.ext (unique_pair sep (hP _ h.1) (hP _ k.1) h.2 k.2 e).1
    (unique_pair sep (hP _ h.1) (hP _ k.1) h.2 k.2 e).2

/-- Shifts are counted in the subspace generated by the two rows. -/
def shifts (A B U : Finset V) : Finset V :=
  U.filter fun g => ∀ b ∈ B, g+b ∈ sumset A B

theorem nine_shifts (ha : 0 ∈ A) (hb : 0 ∈ B) (a3 : A.card=3) (b4 : B.card=4)
    (sep : separated A B)
    (meet : ∃ x : V, x ≠ 0 ∧ x ∈ lin A ∧ x ∈ lin B) :
    ∃ (U : Finset V) (h : V), (∀ x, x ∈ U ↔ x ∈ lin A ⊔ lin B) ∧
      h ∈ lin A ∧ h ∉ A ∧ U.card = 16 ∧ (sumset A B).card = 12 ∧
      (sumset B B).card = 7 ∧ U \ sumset A B = B.image (h + ·) ∧
      shifts A B U = U \ (sumset B B).image (h + ·) ∧
      (shifts A B U).card = 9 ∧ (shifts A B U \ A).card = 6 := by
  let x := ∑ b ∈ B,b
  obtain ⟨hn,hp⟩ := total_in_plane hb b4 sep meet
  obtain ⟨hdbl,seven⟩ := doubles hb b4 sep (x:=x) rfl hn hp
  obtain ⟨h,hh,miss,gap⟩ := plane_gap ha a3
  let P := insert h A
  have inP : ∀ p, p ∈ P ↔ p ∈ lin A := by
    intro p
    constructor
    · intro m
      rcases mem_insert.mp m with e|t
      · rwa [e]
      exact Submodule.subset_span t
    · exact fun m => mem_insert.mpr (gap p m).symm
  let U := sumset P B
  have p0 : (0:V) ∈ P := (inP 0).mpr (lin A).zero_mem
  have pp : ∀ p ∈ P, p ∈ lin A := fun _ ht => (inP _).mp ht
  have plane : ∀ p ∈ P, p ∈ U := fun p ht => mem_sumset.mpr ⟨p,ht,0,hb,(add_zero _).symm⟩
  have side : ∀ b ∈ B, b ∈ U := fun b ht => mem_sumset.mpr ⟨0,p0,b,ht,(zero_add _).symm⟩
  have closed : ∀ g ∈ U, ∀ f ∈ U, g+f ∈ U := by
    intro g hg f hf
    obtain ⟨p,pP,u,hu,rfl⟩ := mem_sumset.mp hg
    obtain ⟨q,qP,v,hv,rfl⟩ := mem_sumset.mp hf
    have pq := (lin A).add_mem (pp _ pP) (pp _ qP)
    have uv : u+v ∈ sumset B B := mem_sumset.mpr ⟨u,hu,v,hv,rfl⟩
    rw [hdbl] at uv
    rw [add_add_add_comm]
    apply mem_sumset.mpr
    rcases mem_union.mp uv with ok|other
    · exact ⟨_,(inP _).mpr pq,_,ok,rfl⟩
    obtain ⟨w,hw,he⟩ := mem_image.mp other
    rw [← he,← add_assoc]
    exact ⟨_,(inP _).mpr ((lin A).add_mem pq hp),_,(mem_erase.mp hw).2,rfl⟩
  have spanU : ∀ g, g ∈ U ↔ g ∈ lin A ⊔ lin B := by
    intro g
    constructor
    · intro hg
      obtain ⟨p,ph,b,bh,rfl⟩ := mem_sumset.mp hg
      exact Submodule.mem_sup.mpr ⟨p,pp _ ph,b,Submodule.subset_span bh,rfl⟩
    · intro hg
      obtain ⟨p,ph,b,bh,rfl⟩ := Submodule.mem_sup.mp hg
      apply closed _ (plane _ ((inP _).mpr ph))
      obtain ⟨T,hs,rfl⟩ := binary_subset_sum bh
      clear hg bh
      induction T using Finset.induction_on with
      | empty => simpa using plane _ p0
      | @insert u t h ih =>
        rw [sum_insert h]
        obtain ⟨hu,hsub⟩ := insert_subset_iff.mp hs
        exact closed _ (side _ hu) _ (ih hsub)
  have size : U.card = 16 := by
    rw [show U = sumset P B from rfl,punctured A B sep pp]
    unfold P
    rw [card_insert_of_notMem miss,a3,b4]
  have twelve : (sumset A B).card = 12 := by
    rw [punctured A B sep (fun _ ha => Submodule.subset_span ha),a3,b4]
  have hole : U \ sumset A B = B.image (h+·) := by
    ext u
    rw [mem_sdiff,mem_image]
    constructor
    · rintro ⟨hu,hnot⟩
      obtain ⟨p,ph,b,bh,rfl⟩ := mem_sumset.mp hu
      rcases mem_insert.mp ph with e|e
      · exact ⟨b,bh,by rw [e]⟩
      exact (hnot (mem_sumset.mpr ⟨p,e,b,bh,rfl⟩)).elim
    · rintro ⟨b,bh,rfl⟩
      refine ⟨mem_sumset.mpr ⟨_,(inP _).mpr hh,_,bh,rfl⟩,?_⟩
      intro he
      obtain ⟨p,ph,v,vh,eq⟩ := mem_sumset.mp he
      exact miss ((unique_pair sep hh (Submodule.subset_span ph) bh vh eq).1.symm ▸ ph)
  have eq : shifts A B U = U \ (sumset B B).image (h+·) := by
    ext g
    rw [shifts,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨gu,good⟩
      refine ⟨gu,?_⟩
      intro hbad
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hbad
      obtain ⟨b,bh,c,ch,rfl⟩ := mem_sumset.mp hv
      have hg := good c ch
      rw [add_assoc,xcancel'] at hg
      have hz : h+b ∈ U \ sumset A B := by rw [hole];exact mem_image.mpr ⟨b,bh,rfl⟩
      exact (mem_sdiff.mp hz).2 hg
    · rintro ⟨gu,nt⟩
      refine ⟨gu,?_⟩
      intro b bh
      by_contra bad
      have zz := mem_sdiff.mpr ⟨closed _ gu _ (side _ bh),bad⟩
      rw [hole] at zz
      obtain ⟨c,ch,he⟩ := mem_image.mp zz
      exact nt (mem_image.mpr ⟨c+b,mem_sumset.mpr ⟨c,ch,b,bh,rfl⟩,by
        rw [← add_assoc,he,xcancel']⟩)
  have nine : (shifts A B U).card = 9 := by
    have hsub : (sumset B B).image (h+·) ⊆ U := by
      intro z hz
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
      obtain ⟨b,bh,c,ch,rfl⟩ := mem_sumset.mp hd
      exact closed _ (plane _ ((inP _).mpr hh)) _ (closed _ (side _ bh) _ (side _ ch))
    rw [eq,card_sdiff_of_subset hsub,size,
      card_image_of_injective _ (fun _ _ e => add_left_cancel e),seven]
  have hsub : A ⊆ shifts A B U := by
    intro p ph
    exact mem_filter.mpr ⟨plane _ (mem_insert_of_mem ph),fun b bh => mem_sumset.mpr ⟨p,ph,b,bh,rfl⟩⟩
  exact ⟨U,h,spanU,hh,miss,size,twelve,seven,hole,eq,nine,
    by rw [card_sdiff_of_subset hsub,nine,a3]⟩

/-- A second proof of the four-point exclusion, this time using the six
    forbidden extensions counted in the manuscript. -/
theorem four_exclusion (ha : 0 ∈ A) (hb : 0 ∈ B) (a3 : A.card=3) (b4 : B.card=4)
    (ma : MaxLeft A B) (mb : MaxLeft B A)
    (meet : ∃ x : V, x ≠ 0 ∧ x ∈ lin A ∧ x ∈ lin B) : False := by
  have sep : separated A B :=
    fun _ hu _ hv h => no_collision ha a3 b4.le ma mb hu hv h
  obtain ⟨U,_,_,_,_,_,_,_,_,_,_,six⟩ := nine_shifts ha hb a3 b4 sep meet
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (shifts A B U \ A).card by omega)
  obtain ⟨good,miss⟩ := mem_sdiff.mp hg
  exact miss (ma g (fun b bh => mem_sumset.mp ((mem_filter.mp good).2 b bh)))

/-! Non-vacuity check for the local numerical implication. Over this
    actual four-bit example, one-sided non-extendibility alone cannot
    substitute for the second identity. -/
namespace Example
abbrev Bit := ZMod 2
abbrev Four := Bit × Bit × Bit × Bit
def plane : Finset Four := {(0,0,0,0),(1,0,0,0),(0,1,0,0)}
def transv : Finset Four := {(0,0,0,0),(0,0,1,0),(0,0,0,1),(1,0,1,1)}
theorem concrete :
    (sumset plane transv).card = 12 ∧ (sumset transv transv).card = 7 ∧
    (shifts plane transv univ).card = 9 ∧ (shifts transv plane univ).card = 4 ∧
    shifts transv plane univ = transv ∧ (shifts plane transv univ \ plane).card = 6 := by
  decide +kernel
end Example
end Primrose.Nine
