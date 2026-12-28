module

public import CyclicRows

@[expose] public section

/-! §2. One irregular row suffices, two need not; general cyclic intervals. -/
namespace Primrose

open Finset Ten

namespace Displacement

variable {I V : Type} [Fintype I] [Fintype V] [AddCommGroup V]

/-- The matching equivalence of Lemma 3 written in the original row names. -/
theorem lemma3_match (hsize : Fintype.card I = Fintype.card V)
    (a : I → V) (S : I → Finset V) :
    (∃ y z : I ≃ V, ∀ i, member a S i (y i) (z i)) ↔ reach S univ (target a) := by
  constructor
  · rintro ⟨y,z,h⟩
    exact ⟨fun i => offset a i (y i) (z i),fun i _ => h i,full_sum a y z⟩
  · rintro ⟨f,hf,hs⟩
    obtain ⟨y,z,h⟩ := realise hsize a f hs
    exact ⟨y,z,fun i => by rw [member,h];exact hf i (mem_univ _)⟩

/-- Outside one distinguished row the only requirement is that membership
is invariant under a common translation of column and symbol. On that row
the support is an arbitrary relation. -/
theorem irregular (hsize : Fintype.card I = Fintype.card V)
    (R : I → V → V → Prop) (i : I)
    (regular : ∀ j ≠ i, ∀ b c t, R j b c → R j (b+t) (c+t)) :
    (∃ y z : I ≃ V, ∀ j, R j (y j) (z j)) ↔
    ∃ f : I → V, (∀ j, ∃ b c, R j b c ∧ c-b=f j) ∧ ∑ j, f j = 0 := by
  constructor
  · rintro ⟨y,z,h⟩
    refine ⟨fun j => z j-y j,fun j => ⟨_,_,h j,rfl⟩,?_⟩
    rw [sum_sub_distrib,z.sum_comp (fun x => x), y.sum_comp (fun x => x), sub_self]
  · rintro ⟨f,hf,hs⟩
    obtain ⟨y,z,h⟩ := hall hsize f hs
    obtain ⟨b,c,r,hbc⟩ := hf i
    let t := b-y i
    refine ⟨y.trans (Equiv.addRight t), z.trans (Equiv.addRight t),?_⟩
    intro j
    change R j (y j+t) (z j+t)
    by_cases e : j=i
    · subst j
      have h₁ : y i+t=b := add_sub_cancel _ _
      have h₂ : z i+t=c := by
        calc
          _ = z i-y i+b := by unfold t; abel
          _ = _ := by rw [h,← hbc,sub_add_cancel]
      rwa [h₁,h₂]
    obtain ⟨u,v,hv,eq⟩ := hf j
    have hw := regular j e u v (y j+t-u) hv
    have he : v+(y j+t-u)=z j+t := by
      calc
        _ = (v-u)+(y j+t) := by abel
        _ = (z j-y j)+(y j+t) := by rw [eq,h]
        _ = _ := by abel
    rwa [add_sub_cancel,he] at hw

/-- The two exceptional rows in the manuscript's Z/4 example. -/
def twoPinned (i : Fin 4) (b c : ZMod 4) : Prop :=
  if i=0 then b=0 ∧ c=0 else if i=1 then b=1 ∧ c=1 else c-b=2

theorem two_pins_fail :
    (∃ f : Fin 4 → ZMod 4, (∀ j, ∃ b c, twoPinned j b c ∧ c-b=f j) ∧ ∑ j, f j = 0) ∧
    (¬∃ y z : Fin 4 ≃ ZMod 4, ∀ j, twoPinned j (y j) (z j)) := by
  constructor
  · refine ⟨fun i => if i=0 ∨ i=1 then 0 else 2,?_,?_⟩
    · intro j
      by_cases e : j=0
      · exact ⟨0,0,by simp [twoPinned,e]⟩
      by_cases f : j=1
      · exact ⟨1,1,by simp [twoPinned,f]⟩
      exact ⟨0,2,by simp [twoPinned,e,f]⟩
    · rw [Fin.sum_univ_four]
      decide
  · rintro ⟨y,z,h⟩
    have h0 : y 0=0 ∧ z 0=0 := by simpa [twoPinned] using h 0
    have h1 : y 1=1 ∧ z 1=1 := by simpa [twoPinned] using h 1
    have h2 : z 2-y 2=2 := by simpa [twoPinned] using h 2
    have neq (f : Fin 4 ≃ ZMod 4) (a : f 0=0) (b : f 1=1) :
        f 2 ≠ 0 ∧ f 2 ≠ 1 := by
      exact ⟨fun h => (by decide : (2 : Fin 4) ≠ 0) (f.injective (h.trans a.symm)),
        fun h => (by decide : (2 : Fin 4) ≠ 1) (f.injective (h.trans b.symm))⟩
    have bad : ∀ u v : ZMod 4, (u≠0 ∧ u≠1) → (v≠0 ∧ v≠1) → v-u ≠ 2 := by decide
    exact bad _ _ (neq y h0.1 h1.1) (neq z h0.2 h1.2) h2

end Displacement

namespace Cyclic
variable {m : ℕ} [NeZero m] {W : ZMod m → ℕ}

/-- Arbitrary-width interval construction. The side-two endpoint permits
zero widths on both rows. -/
theorem interval_general (hm : 2 ≤ m) (hW : ∑ j,W j = m-2) :
    let S := fun j => low m (W j)
    let a := Construction.change (-1:ZMod m)
    physicalSaturated a S ∧ (edges a S).card = 2*m^2-2*m ∧
      (1 ≤ W (-1) → completePairs a S) := by
  let S := fun j => low m (W j)
  let a := Construction.change (-1:ZMod m)
  have hn : (∑ i,W i) < m := by omega
  have hsize (i : ZMod m) : (S i).card = W i+1 :=
    low_size ((single_le_sum (s:=univ) (f:=W) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt hn)
  change physicalSaturated a S ∧ (edges a S).card = _ ∧ (1 ≤ W (-1) → completePairs a S)
  refine ⟨?_,?_,fun h => Construction.complete _ (fun _ => low_zero _ _)
    (one_not_zero hm) (one_low hm h)⟩
  · apply (Displacement.actual_saturation (a:=a) (S:=S) rfl).mpr
    rw [show target a = _ from Construction.target_change _]
    constructor
    · rw [low_reach (W:=W) (fun _ _ => rfl) hn, in_low,minus_one (by omega),hW]
      omega
    intro i hi u hu
    have ha : W i < u.val := lt_of_not_ge (mt (in_low u).mpr hu)
    have hh := sum_erase_add univ W hi
    have h₁ := u.val_lt
    have h₂ : u.val ≤ (-1 : ZMod m).val := by rw [minus_one (by omega)];omega
    rw [low_reach (W:=W) (fun _ _ => rfl) (by omega),in_low,ZMod.val_sub h₂,
      minus_one (by omega)]
    omega
  · rw [edges_card, ZMod.card, sum_congr rfl (fun i _ => hsize i),sum_add_distrib,
      hW,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_one]
    have eq : m*(m-2)+m*2=m*m := by rw [← mul_add,Nat.sub_add_cancel hm]
    rw [mul_add,pow_two];omega

end Cyclic
end Primrose
