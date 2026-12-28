module

public import DisplacementExtras
public import Padding
public import Theorem1

@[expose] public section

/-! An explicit finite-state decision recurrence for §7.
One list position per row. The two stated input descriptions have the
same test, since legal copies of singleton rows add zero offset. -/
namespace Primrose.DP
open Finset Ten
variable {I V : Type} [DecidableEq I] [Fintype I] [AddCommGroup V] [Fintype V] [DecidableEq V]

def next (A B : Finset V) : Finset V :=
  (A ×ˢ B).image (fun x => x.1 + x.2)

def run (S : I → Finset V) : List I → Finset V
 | [] => {0}
 | i :: t => next (run S t) (S i)

def transitions (S : I → Finset V) : List I → ℕ
 | [] => 0
 | i :: t => transitions S t + ((run S t) ×ˢ S i).card

omit [Fintype V] [Fintype I] in
theorem run_iff (S : I → Finset V) (t : List I) (nd : t.Nodup) (x : V) :
    x ∈ run S t ↔ reach S t.toFinset x := by
  induction t generalizing x with
  | nil =>
    simp [run,reach,eq_comm]
  | cons i t ih =>
    obtain ⟨hn,hn'⟩ := List.nodup_cons.mp nd
    have hi : i ∉ t.toFinset := by simpa using hn
    rw [List.toFinset_cons,run,next,mem_image]
    constructor
    · rintro ⟨⟨y,b⟩,m,eq⟩
      obtain ⟨hx,hb⟩ := mem_product.mp m
      change y+b=x at eq
      subst x
      apply put_back (mem_insert_self i _) hb
      rw [erase_insert hi,add_sub_cancel_right]
      exact (ih hn' y).mp hx
    rintro ⟨f,hf,eq⟩
    refine ⟨(∑ j ∈ t.toFinset,f j,f i), mem_product.mpr ⟨?_,hf _ (mem_insert_self _ _)⟩,?_⟩
    · exact (ih hn' _).mpr ⟨f,fun _ h => hf _ (mem_insert_of_mem h),rfl⟩
    change (∑ j ∈ t.toFinset, f j) + f i = x
    rw [sum_insert hi] at eq
    rwa [add_comm]

omit [DecidableEq I] [Fintype I] in
theorem sizes (S : I → Finset V) (t : List I) :
    (run S t).card ≤ Fintype.card V ∧
    transitions S t ≤ t.length * Fintype.card V^2 := by
  refine ⟨card_le_univ _,?_⟩
  induction t with
  | nil => simp [transitions]
  | cons i t h =>
    rw [transitions,card_product,List.length_cons,Nat.add_mul,one_mul,pow_two]
    rw [pow_two] at h
    exact Nat.add_le_add h (Nat.mul_le_mul (card_le_univ _) (card_le_univ _))

theorem complete (card : Fintype.card I = Fintype.card V) (a : I → V) (S : I → Finset V) :
    let t := (univ : Finset I).toList
    ((∃ y z : I ≃ V, ∀ i, member a S i (y i) (z i)) ↔ target a ∈ run S t) ∧
    transitions S t ≤ Fintype.card V^3 := by
  dsimp
  rw [Displacement.lemma3_match card,run_iff S _ (nodup_toList _),toList_toFinset]
  refine ⟨Iff.rfl,?_⟩
  apply (sizes S _).2.trans
  simp [card,pow_succ,Nat.mul_comm]

open Clones
variable {p : ℕ}

omit [DecidableEq I] [Fintype I] in
theorem copied {x y z : Fin p ↪ V} {a : V → V} {S : V → Finset V}
    (neutral : ∀ i,z i = a (x i) + y i)
    (only : ∀ i,S (x i)={0}) :
    (∃ σ τ : Side V p ≃ Side V p, ∀ i,
        Host.chart (row a x) (down y) (down z) (lists S x) i (σ i) (τ i)) ↔
      target a ∈ run S univ.toList := by
  rw [run_iff _ _ (nodup_toList _),toList_toFinset]
  constructor
  · intro matchH
    by_contra no
    exact no_match neutral only no matchH
  intro h
  obtain ⟨u,v,h⟩ := (Displacement.lemma3_match rfl a S).mpr h
  refine ⟨Equiv.sumCongr u (Equiv.refl _), Equiv.sumCongr v (Equiv.refl _),?_⟩
  rintro (i|i)
  · exact h i
  · change z i-y i-a (x i) ∈ S (x i)
    rw [neutral,add_sub_cancel_right,sub_self,only]
    simp

end Primrose.DP
