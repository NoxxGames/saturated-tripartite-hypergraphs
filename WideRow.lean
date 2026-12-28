module

public import DamagedSigned

@[expose] public section

/-! Alternative to a graph edge-connectivity argument: two failed
comparisons in different level sets consume at least twice as many
deletions as there are completely undamaged displacements. -/
namespace Primrose.SignedPart
open Finset Ten

variable {V W I : Type} [AddCommGroup V] [AddCommGroup W] [Fintype V]
variable {g h : V → W} {a : V} {F : W} {S : Finset V} {E : Finset (V × V)}

omit [AddCommGroup W] in
/-- A failure of periodicity must also be visible from a different value.
Apply the translation to the complement of the proposed starting level. -/
theorem second_failure {x t : V} (bad : g (x+t) ≠ g x) :
    ∃ y, g y ≠ g x ∧ g (y+t) ≠ g y := by
  classical
  let C := univ.filter (fun y => g y ≠ g x)
  let p : V → V := fun y => y+t
  by_contra! no
  have sub : C.image p ⊆ C := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have ne := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [show g (p y) = g y from no y ne];exact ne⟩
  have inj : Function.Injective p := fun _ _ e => add_right_cancel e
  have eq := eq_of_subset_of_card_le sub (card_image_of_injective _ inj).ge
  have hx : p x ∈ C := mem_filter.mpr ⟨mem_univ _,bad⟩
  obtain ⟨w,hw,we⟩ := mem_image.mp (eq.symm ▸ hx : p x ∈ C.image p)
  exact (mem_filter.mp hw).2 (congrArg g (inj we))

/-- The physical pairs on a single row are (b,b+a+δ). Damage on this row
alone is counted, including any unavailable pairs originally outside the row. -/
theorem pivot_restore (size : E.card < S.card)
    (law : ∀ d ∈ S, ∀ b : V, (b,b+a+d) ∉ E → F + g b = h (b+a+d)) :
    ∀ d ∈ S, ∀ b : V, F + g b = h (b+a+d) := by
  classical
  let label : V × V → V := fun p => p.2 - (p.1+a)
  let D := E.image label
  let G := S \ D
  have small : D.card < S.card := lt_of_le_of_lt card_image_le size
  obtain ⟨v,hv,hd⟩ := exists_mem_notMem_of_card_lt_card small
  have vg : v ∈ G := mem_sdiff.mpr ⟨hv,hd⟩
  have clean (d : V) (h₀ : d ∈ G) (b : V) : F + g b = h (b+a+d) := by
    apply law d (mem_sdiff.mp h₀).1
    intro he
    exact (mem_sdiff.mp h₀).2 (mem_image.mpr ⟨_,he,by simp [label]⟩)
  have expand (d b : V) : h (b+a+d) = F + g (b+(d-v)) := by
    rw [clean v vg, show b+(d-v)+a+v=b+a+d by abel]
  have period (d : V) (hg : d ∈ G) (b : V) : g (b+(d-v)) = g b :=
    add_left_cancel ((expand d b).symm.trans (clean d hg b).symm)
  intro d hs x
  rw [expand]
  by_contra hbad
  have fail : g (x+(d-v)) ≠ g x := fun h => hbad (by rw [h])
  obtain ⟨y,neq,fail'⟩ := second_failure fail
  let C := E.filter (fun p => label p = d)
  let pack := fun (b s : V) => (b+(s-v), b+(s-v)+a+d)
  have many (b : V) (hb : g (b+(d-v)) ≠ g b) : G.image (pack b) ⊆ C := by
    intro p hp
    obtain ⟨s,hg,rfl⟩ := mem_image.mp hp
    refine mem_filter.mpr ⟨?_,by simp [pack,label]⟩
    by_contra hn
    have he := law d hs (b+(s-v)) hn
    rw [expand,period _ hg,show b+(s-v)+(d-v)=b+(d-v)+(s-v) by abel,period _ hg] at he
    exact hb (add_left_cancel he.symm)
  have ds : Disjoint (G.image (pack x)) (G.image (pack y)) := by
    apply disjoint_left.mpr
    intro p h₁ h₂
    obtain ⟨s,hs',rfl⟩ := mem_image.mp h₁
    obtain ⟨w,hw,eq⟩ := mem_image.mp h₂
    have h : y+(w-v) = x+(s-v) := congrArg Prod.fst eq
    exact neq ((period _ hw y).symm.trans ((congrArg g h).trans (period _ hs' x)))
  have inj (b : V) : Function.Injective (pack b) := by
    intro j k he
    have h₁ : b+(j-v) = b+(k-v) := congrArg Prod.fst he
    exact sub_left_injective (add_left_cancel h₁)
  have large := card_le_card (union_subset (many x fail) (many y fail'))
  rw [card_union_of_disjoint ds,card_image_of_injective _ (inj x),
    card_image_of_injective _ (inj y)] at large
  have few : D ⊆ insert d ((E \ C).image label) := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    by_cases he : label p = d
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert_of_mem (mem_image.mpr ⟨p,mem_sdiff.mpr ⟨hp,
        fun h => he (mem_filter.mp h).2⟩,rfl⟩)
  have bound : D.card ≤ (E \ C).card+1 :=
    (card_le_card few).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))
  have sumABC := card_sdiff_add_card_eq_card (show C ⊆ E from filter_subset _ _)
  have whole : G.card + (S ∩ D).card = S.card := by
    rw [← card_union_of_disjoint (show Disjoint G (S ∩ D) from
      disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp k).2)]
    exact congrArg card (sdiff_union_inter S D)
  have limit : (S ∩ D).card ≤ D.card := card_le_card inter_subset_right
  have pos : 0 < G.card := card_pos.mpr ⟨v,vg⟩
  omega

end Primrose.SignedPart
