module

public import PhysicalTen

@[expose] public section

/-! Marshall Hall Jr.'s displacement theorem in the original finite abelian group.
First match any strictly shorter list. To make room for the next request,
write each old displacement as c - (column + reflectedSymbol), and
reverse one component of that partial directed permutation.
The last request is forced by the sum. -/
namespace Primrose
open Finset Ten

namespace Displacement
variable {I V : Type}

-- Pullback closure of a sink separates it from any other sink. No path lengths needed.
theorem separate {s : Finset I} {f g : I → V} {x y : V}
    (inj : Set.InjOn f ↑s) (xy : x ≠ y)
    (fx : ∀ i ∈ s, f i ≠ x) (fy : ∀ i ∈ s, f i ≠ y) :
    ∃ P : V → Prop, P y ∧ ¬P x ∧ (∀ i ∈ s, P (f i) ↔ P (g i)) := by
  let P := fun v : V => ∀ Q : V → Prop, Q y → (∀ i ∈ s, Q (g i) → Q (f i)) → Q v
  refine ⟨P, fun _ h _ => h, fun hx => ?_, ?_⟩
  · exact hx (fun v => v ≠ x) (Ne.symm xy) (fun i hi _ => fx i hi) rfl
  · intro i hi
    refine ⟨fun h Q qy qc => ?_, fun h Q qy qc => qc i hi (h Q qy qc)⟩
    let Q' := fun v => Q v ∧ ∀ j ∈ s, f j = v → Q (g j)
    have hy' : Q' y := ⟨qy,fun j hj h' => (fy j hj h').elim⟩
    have step : ∀ j ∈ s, Q' (g j) → Q' (f j) := by
      intro j hj hj'
      refine ⟨qc j hj hj'.1,?_⟩
      intro k hk he
      rw [inj hk hj he]
      exact hj'.1
    exact (h Q' hy' step).2 i hi rfl

theorem extend [DecidableEq I] {s : Finset I} (f : I → V) (i : I) (x : V)
    (hf : Set.InjOn f ↑s) (free : ∀ j ∈ s, f j ≠ x) :
    Set.InjOn (Function.update f i x) ↑(insert i s) := by
  intro a ha b hb h
  change a ∈ insert i s at ha
  change b ∈ insert i s at hb
  by_cases ea : a = i
  · by_cases eb : b = i
    · exact ea.trans eb.symm
    · rw [ea,Function.update_self,Function.update_of_ne eb] at h
      exact (free b ((mem_insert.mp hb).resolve_left eb) h.symm).elim
  · by_cases eb : b = i
    · rw [eb,Function.update_self,Function.update_of_ne ea] at h
      exact (free a ((mem_insert.mp ha).resolve_left ea) h).elim
    rw [Function.update_of_ne ea,Function.update_of_ne eb] at h
    exact hf ((mem_insert.mp ha).resolve_left ea) ((mem_insert.mp hb).resolve_left eb) h

variable [AddCommGroup V]

theorem split_arcs {s : Finset I} {f g : I → V} {x y : V}
    (hf : Set.InjOn f ↑s) (hg : Set.InjOn g ↑s) (xy : x ≠ y)
    (fx : ∀ i ∈ s, f i ≠ x) (fy : ∀ i ∈ s, f i ≠ y) :
    ∃ f' g' : I → V, Set.InjOn f' ↑s ∧ Set.InjOn g' ↑s ∧
      (∀ i ∈ s, f' i ≠ x) ∧ (∀ i ∈ s, g' i ≠ y) ∧
      ∀ i ∈ s, f' i + g' i = f i + g i := by
  classical
  obtain ⟨P,py,px,stable⟩ := separate (g := g) hf xy fx fy
  let f' := fun i => if P (f i) then g i else f i
  let g' := fun i => if P (f i) then f i else g i
  have pf : ∀ i ∈ s, P (f' i) ↔ P (f i) := by
    intro i hi
    dsimp [f']
    split
    · exact (stable i hi).symm
    · rfl
  have pg : ∀ i ∈ s, P (g' i) ↔ P (f i) := by
    intro i hi
    dsimp [g']
    split
    · rfl
    · exact (stable i hi).symm
  refine ⟨f',g',?_,?_,?_,?_,?_⟩
  · intro a ha b hb e
    have hp : P (f a) ↔ P (f b) := by rw [← pf a ha,← pf b hb,e]
    by_cases pa : P (f a)
    · exact hg ha hb (by simpa [f',pa,hp.mp pa] using e)
    · exact hf ha hb (by simpa [f',pa,mt hp.mpr pa] using e)
  · intro a ha b hb e
    have hp : P (f a) ↔ P (f b) := by rw [← pg a ha,← pg b hb,e]
    by_cases pa : P (f a)
    · exact hf ha hb (by simpa [g',pa,hp.mp pa] using e)
    · exact hg ha hb (by simpa [g',pa,mt hp.mpr pa] using e)
  · intro i hi e
    have h : ¬ P (f i) := fun h => px (e ▸ ((pf i hi).mpr h))
    exact fx i hi (by simpa [f',h] using e)
  · intro i hi e
    have h : P (f i) := (pg i hi).mp (by rw [e]; exact py)
    exact fy i hi (by simpa [g',h] using e)
  · intro i _
    dsimp [f',g']
    split <;> simp [add_comm]

omit [AddCommGroup V] in
theorem avoid [Fintype V] {s : Finset I} (f : I → V)
    (h : s.card < Fintype.card V) : ∃ x : V, ∀ i ∈ s, f i ≠ x := by
  classical
  have hc : (s.image f).card < (univ : Finset V).card := by
    rw [card_univ]
    exact lt_of_le_of_lt card_image_le h
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hc
  exact ⟨x, fun i hi h' => hx (mem_image.mpr ⟨i,hi,h'⟩)⟩

theorem short [Fintype V] (r : I → V) (s : Finset I) (h : s.card < Fintype.card V) :
    ∃ f g : I → V, Set.InjOn f ↑s ∧ Set.InjOn g ↑s ∧ ∀ i ∈ s, g i - f i = r i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,fun _ => 0,by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at h
    obtain ⟨f,g,hf,hg,diff⟩ := ih (by omega)
    obtain ⟨x,fx⟩ := avoid f (show s.card < Fintype.card V by omega)
    obtain ⟨y,fy⟩ := avoid (Function.update f i x) (s := insert i s)
      (by rw [card_insert_of_notMem hi]; exact h)
    have xy : x ≠ y := by simpa using fy i (mem_insert_self i s)
    have fy' : ∀ j ∈ s, f j ≠ y := by
      intro j hj
      have u : j ≠ i := by rintro rfl; exact hi hj
      simpa [u] using fy j (mem_insert_of_mem hj)
    let c := r i + x + y
    let reflected := fun j => c - g j
    have hr : Set.InjOn reflected ↑s := by
      intro a ha b hb he
      exact hg ha hb (sub_right_injective he)
    obtain ⟨u,v,hu,hv,ux,vy,sums⟩ := split_arcs hf hr xy fx fy'
    let U := Function.update u i x
    let W := Function.update v i y
    have hw := extend v i y hv vy
    refine ⟨U,fun j => c - W j,extend u i x hu ux,?_,?_⟩
    · intro a ha b hb he
      exact hw ha hb (sub_right_injective he)
    · intro j hj
      rcases mem_insert.mp hj with rfl|hjs
      · simp only [W,U,Function.update_self,c]; abel
      · have hji : j ≠ i := by rintro rfl; exact hi hjs
        simp only [W,U,Function.update_of_ne hji]
        calc
          c - v j - u j = c - (u j + v j) := by abel
          _ = c - (f j + (c - g j)) := by rw [sums j hjs]
          _ = g j - f j := by abel
          _ = r j := diff j hjs

variable [Fintype V] [Fintype I]

/-- Marshall Hall Jr., Proc. AMS 3 (1952). The permutations use the actual
    index set I, so repeated prescribed differences retain their row names. -/
theorem hall (m : Fintype.card I = Fintype.card V) (r : I → V)
    (zero : ∑ i, r i = 0) :
    ∃ y z : I ≃ V, ∀ i, z i - y i = r i := by
  classical
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by rw [m]; exact Fintype.card_pos)
  let s := (univ : Finset I).erase i
  have h : s.card < Fintype.card V := by
    rw [← m,← card_univ]
    exact card_lt_card (erase_ssubset (mem_univ i))
  obtain ⟨f,g,hf,hg,hd⟩ := short r s h
  have extendOne : ∀ h : I → V, Set.InjOn h ↑s → ∃ e : I ≃ V, ∀ j ∈ s, e j = h j := by
    intro p hp
    obtain ⟨x,hx⟩ := avoid p h
    have hin := extend p i x hp hx
    have inject : Function.Injective (Function.update p i x) := by
      intro a b he
      have h₀ : insert i s = univ := insert_erase (mem_univ i)
      rw [h₀] at hin
      exact hin (mem_univ a) (mem_univ b) he
    refine ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inject,m⟩),?_⟩
    intro j hj
    exact Function.update_of_ne (mem_erase.mp hj).1 _ _
  obtain ⟨y,hy⟩ := extendOne f hf
  obtain ⟨z,hz⟩ := extendOne g hg
  have partialEq : ∀ j ∈ s, z j - y j = r j := by
    intro j hj
    rw [hy j hj,hz j hj,hd _ hj]
  refine ⟨y,z,?_⟩
  intro j
  by_cases he : j = i
  · subst j
    have total : ∑ j, (z j - y j) = ∑ j, r j := by
      rw [sum_sub_distrib,zero]
      have a : ∑ j, z j = ∑ u : V, u := z.sum_comp id
      have b : ∑ j, y j = ∑ u : V, u := y.sum_comp id
      rw [a,b,sub_self]
    have part : ∑ j ∈ s, (z j - y j) = ∑ j ∈ s, r j := sum_congr rfl partialEq
    apply add_left_cancel (a := ∑ j ∈ s, r j)
    conv_lhs => lhs; rw [← part]
    unfold s
    rw [sum_erase_add _ (fun j => z j - y j) (mem_univ i),sum_erase_add _ r (mem_univ i),total]
  · exact partialEq j (mem_erase.mpr ⟨he,mem_univ j⟩)

theorem realise (m : Fintype.card I = Fintype.card V) (a f : I → V)
    (hs : ∑ i, f i = target a) :
    ∃ y z : I ≃ V, ∀ i, offset a i (y i) (z i) = f i := by
  obtain ⟨y,z,hy⟩ := hall m (fun i => f i + a i) (by
    rw [sum_add_distrib,hs,target,neg_add_cancel])
  exact ⟨y,z,fun i => by rw [offset,hy i,add_sub_cancel_right]⟩

theorem no_sum (m : Fintype.card I = Fintype.card V) {a : I → V} {S : I → Finset V}
    (hno : ¬ ∃ y z : I ≃ V, ∀ i, offset a i (y i) (z i) ∈ S i) :
    ¬ reach S univ (target a) := by
  rintro ⟨f,hf,h⟩
  obtain ⟨y,z,hd⟩ := realise m a f h
  exact hno ⟨y,z,fun i => by rw [hd];exact hf i (mem_univ i)⟩

theorem actual_saturation [DecidableEq I] (m : Fintype.card I = Fintype.card V)
    {a : I → V} {S : I → Finset V} :
    physicalSaturated a S ↔ saturated S univ (target a) := by
  constructor
  · intro h
    exact ⟨no_sum m h.1,fun i _ _ hu => repair_reach h i hu⟩
  rintro ⟨no,inserted⟩
  constructor
  · rintro ⟨y,z,h⟩
    exact no ⟨fun i => offset a i (y i) (z i),fun i _ => h i,full_sum a y z⟩
  intro i b c miss
  obtain ⟨f,hf,hs⟩ := inserted i (mem_univ i) _ miss
  let q := Function.update f i (offset a i b c)
  have hq : ∑ j, q j = target a := by
    unfold q
    rw [sum_update_of_mem (mem_univ i),sdiff_singleton_eq_erase,hs,add_sub_cancel]
  obtain ⟨y,z,hy⟩ := realise m a q hq
  let t := b - y i
  refine ⟨y.trans (Equiv.addRight t),z.trans (Equiv.addRight t),?_⟩
  intro j
  change offset a j (y j + t) (z j + t) ∈ S j ∨
    (j=i ∧ y j+t=b ∧ z j+t=c)
  by_cases he : j=i
  · subst j
    right
    have u := hy i
    simp only [q,Function.update_self,offset,sub_left_inj] at u
    refine ⟨rfl, by dsimp [t]; abel, ?_⟩
    calc
      z i + t = z i - y i + b := by dsimp [t]; abel
      _ = c - b + b := by rw [u]
      _ = c := sub_add_cancel _ _
  · left
    have h : offset a j (y j+t) (z j+t) = offset a j (y j) (z j) := by
      simp [offset]
    rw [h,hy]; unfold q; rw [Function.update_of_ne he]
    exact hf j (mem_erase.mpr ⟨he,mem_univ j⟩)

end Displacement
end Primrose
