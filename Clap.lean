module

public import ClapContacts

@[expose] public section

/-!
# §7: maximal support and all pinned combined tests

The finite Boolean exact-one encoding is indexed by the selected edge in
each incident list. Each unary has two entries, indexed by true or false.
The theorem gives one pinned rational vector of maximum support and
one supported signed integer witness for each requested local assignment.
-/
namespace Primrose.Clap

open Finset
variable {I : Type} [DecidableEq I] [Fintype I]
variable {H : I → I → I → Prop} {X Y Z : Finset I} {i j k : I} {b : Bool}

def blp (H : I → I → I → Prop) (X Y Z : Finset I) (v : Table I ℚ) : Prop :=
  margins X Y Z v ∧
  ∀ a ∈ X, ∀ u ∈ Y, ∀ t ∈ Z, 0 ≤ v a u t ∧ v a u t ≤ 1 ∧
     (¬H a u t → v a u t = 0)

def middle (u v : Table I ℚ) : Table I ℚ :=
  fun i j k => (1/2:ℚ)*(u i j k + v i j k)

abbrev Slot (I : Type) := I × I × I × Bool

def active (X Y Z : Finset I) (v : Table I ℚ) : Finset (Slot I) :=
  univ.filter fun r =>
    r.1 ∈ X ∧ r.2.1 ∈ Y ∧ r.2.2.1 ∈ Z ∧
      (if r.2.2.2 then v r.1 r.2.1 r.2.2.1 else 1-v r.1 r.2.1 r.2.2.1) ≠ 0

omit [DecidableEq I] [Fintype I] in
lemma blp_mid {v w : Table I ℚ} (hv : blp H X Y Z v) (hw : blp H X Y Z w) :
    blp H X Y Z (middle v w) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro a ha
    simp only [middle, ← mul_sum, sum_add_distrib, hv.1.1 a ha, hw.1.1 a ha]
    norm_num
  · intro a ha
    simp only [middle, ← mul_sum, sum_add_distrib, hv.1.2.1 a ha, hw.1.2.1 a ha]
    norm_num
  · intro a ha
    simp only [middle, ← mul_sum, sum_add_distrib, hv.1.2.2 a ha, hw.1.2.2 a ha]
    norm_num
  · intro a ha u hu t ht
    obtain ⟨l,r,s⟩ := hv.2 a ha u hu t ht
    obtain ⟨l',r',s'⟩ := hw.2 a ha u hu t ht
    unfold middle
    exact ⟨by linarith, by linarith, fun h => by simp [s h,s' h]⟩

lemma both {v w : Table I ℚ} (hv : blp H X Y Z v) (hw : blp H X Y Z w) :
    active X Y Z v ∪ active X Y Z w ⊆ active X Y Z (middle v w) := by
  rintro ⟨a,u,t,e⟩ he
  simp only [active,mem_union,mem_filter,mem_univ,true_and] at he ⊢
  have good : a ∈ X ∧ u ∈ Y ∧ t ∈ Z := by
    rcases he with ⟨p,q,r,_⟩ | ⟨p,q,r,_⟩ <;> exact ⟨p,q,r⟩
  obtain ⟨ha,hu,ht⟩ := good
  obtain ⟨l,r,_⟩ := hv.2 a ha u hu t ht
  obtain ⟨l',r',_⟩ := hw.2 a ha u hu t ht
  refine ⟨ha,hu,ht,?_⟩
  unfold middle
  cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true] at he ⊢ <;>
    rcases he with ⟨_,_,_,h⟩|⟨_,_,_,h⟩ <;> intro e0 <;> apply h <;> linarith

def fixed (H : I → I → I → Prop) (X Y Z : Finset I) (i j k : I) (b : Bool)
    (v : Table I ℚ) : Prop :=
  blp H X Y Z v ∧ v i j k = (if b then 1 else 0)

/-- The largest possible coordinate support for the specified pinned system. -/
def widest (H : I → I → I → Prop) (X Y Z : Finset I) (i j k : I) (b : Bool)
    (v : Table I ℚ) : Prop :=
  fixed H X Y Z i j k b v ∧
  ∀ u, fixed H X Y Z i j k b u → active X Y Z u ⊆ active X Y Z v

lemma maximize {v : Table I ℚ} (hv : fixed H X Y Z i j k b v) :
    ∃ w, widest H X Y Z i j k b w := by
  classical
  let D := Finset.univ.powerset.filter fun A : Finset (Slot I) =>
    ∃ w, fixed H X Y Z i j k b w ∧ active X Y Z w = A
  have mem {x} (h : fixed H X Y Z i j k b x) : active X Y Z x ∈ D :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),x,h,rfl⟩
  obtain ⟨A,hA,best⟩ := exists_max_image D Finset.card ⟨_,mem hv⟩
  obtain ⟨w,hw,rfl⟩ := (mem_filter.mp hA).2
  refine ⟨w,hw,?_⟩
  intro u hu
  let z := middle w u
  have hmid : fixed H X Y Z i j k b z := by
    refine ⟨blp_mid hw.1 hu.1,?_⟩
    unfold z middle
    rw [hw.2,hu.2]
    cases b <;> norm_num
  have hsub : active X Y Z w ∪ active X Y Z u ⊆ active X Y Z z := both hw.1 hu.1
  have eq := eq_of_subset_of_card_le (subset_union_left.trans hsub) (best _ (mem hmid))
  rw [eq]
  exact subset_union_right.trans hsub

lemma extend_to_max {v u : Table I ℚ} {w : Table I ℤ}
    (hw : compatible H X Y Z v w)
    (hp : v i j k = (if b then 1 else 0))
    (hu : widest H X Y Z i j k b u) :
    compatible H X Y Z u w := by
  have hf : fixed H X Y Z i j k b v := by
    refine ⟨⟨hw.1,?_⟩,hp⟩
    intro a ha y hy z hz
    obtain ⟨s,t,r,_⟩ := hw.2.2 a ha y hy z hz
    exact ⟨s,t,r⟩
  have sub := hu.2 _ hf
  refine ⟨hu.1.1.1,hw.2.1,?_⟩
  intro a ha y hy z hz
  obtain ⟨l,r,s⟩ := hu.1.1.2 a ha y hy z hz
  obtain ⟨_,_,_,one,zero⟩ := hw.2.2 a ha y hy z hz
  refine ⟨l,r,s,?_,?_⟩
  · intro h
    apply one
    by_contra hn
    have ht := sub (show (a,y,z,true) ∈ active X Y Z v by simp [active,ha,hy,hz,hn])
    simp [active,h] at ht
  · intro h
    apply zero
    by_contra hn
    have ht := sub (show (a,y,z,false) ∈ active X Y Z v by simp [active,ha,hy,hz,hn])
    simp [active,h] at ht

/-- In every legal residue strictly below the depth bound, each local
assignment passes the pinned rational test. The same integer witness is
supported on every maximum-support rational solution of the pinned test. -/
def passesAll (H : I → I → I → Prop) (n : ℕ) : Prop :=
  ∀ T : Finset I, T.card < n → ∀ y z, Host.legal H T y z →
    ∀ i ∉ T, ∀ j ∉ T.image y, ∀ k ∉ T.image z, H i j k →
    ∀ b : Bool,
      let X := univ \ T
      let Y := univ \ T.image y
      let Z := univ \ T.image z
      (∃ u, widest H X Y Z i j k b u) ∧
      (∃ w : Table I ℤ, w i j k = (if b then 1 else 0) ∧
        ∀ u, widest H X Y Z i j k b u → compatible H X Y Z u w)

theorem from_pins {n : ℕ} (h : all_pins H n) : passesAll H n := by
  intro T ht y z hl a ha r hr s hs he t
  obtain ⟨v,w,hvw,hv,hw⟩ := h T ht y z hl a ha r hr s hs he t
  have vf : fixed H (univ \ T) (univ \ T.image y) (univ \ T.image z) a r s t v := by
    refine ⟨⟨hvw.1,?_⟩,hv⟩
    intro u hu o ho l hll
    obtain ⟨x₁,x₂,x₃,_⟩ := hvw.2.2 u hu o ho l hll
    exact ⟨x₁,x₂,x₃⟩
  exact ⟨maximize vf,w,hw,fun _ hm => extend_to_max hvw hv hm⟩

theorem of_certs {n : ℕ} (hc : Host.certs H n) (h2 : two H n) :
    passesAll H n := from_pins (pin_every_assignment hc h2)

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem padded {a c w : I → G} {S : I → Finset G} {p n : ℕ}
    (hz : ∀ i, 0 ∈ S i) (hc : Host.copies c p) (hw : Host.copies w p)
    (hsize : Fintype.card G + p ≤ Fintype.card I) (hk : 2*n ≤ Fintype.card G)
    (h : Host.certs (Host.chart a c w S) n) :
    passesAll (Host.chart a c w S) n :=
  from_pins (padded_pins hz hc hw hsize hk h)

theorem ordinary {a : G → G} {S : G → Finset G} {n : ℕ}
    (hz : ∀ i, 0 ∈ S i) (hk : 2*n ≤ Fintype.card G)
    (pos : positiveThrough a S n) (allS : everySigned a S n) :
    passesAll (Host.chart a id id S) n := from_pins (ordinary_pins hz hk pos allS)

end Primrose.Clap
