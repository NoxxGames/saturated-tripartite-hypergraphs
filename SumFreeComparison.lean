module

public import Theorem1

@[expose] public section

/-! The matching deduction in the comparison to Haviv and Levy in §4.
The external construction supplying the symmetric complete sum-free set
is a premise. No assertion about construction of those sets is imported. -/
namespace Primrose.SumFree
open Finset Ten
variable {V : Type} [AddCommGroup V] [DecidableEq V] {S : Finset V}

structure Hyp (S : Finset V) : Prop where
  symm : ∀ a, a ∈ S ↔ -a ∈ S
  twice : ∀ t, (∃ a ∈ S, ∃ b ∈ S, a + b = t) ↔ t ∉ S
  noPeriod : ∀ v, (∀ x ∈ S, v+x ∈ S) → v=0

omit [DecidableEq V] in
theorem triple (h : Hyp S) (v : V) :
    (∃ x ∈ S,∃ y ∈ S,∃ z ∈ S,x+y+z=v) ↔ v≠0 := by
  constructor
  · rintro ⟨x,hx,y,hy,z,hz,rfl⟩ bad
    exact ((h.twice _).mp ⟨x,hx,y,hy,rfl⟩) ((eq_neg_of_add_eq_zero_left bad).symm ▸
      (h.symm z).mp hz)
  intro hv
  by_contra hn
  apply hv
  apply h.noPeriod
  intro x hx
  by_contra hh
  obtain ⟨y,hy,z,hz,eq⟩ := (h.twice _).mpr hh
  exact hn ⟨y,hy,z,hz,-x,(h.symm x).mp hx,by rw [eq];abel⟩

def shifted (S : Finset V) (s : V) := S.image (·-s)
def family (S : Finset V) (s : V) (J : Finset V) (i : V) : Finset V :=
  if i∈J then shifted S s else {0}

theorem shift_iff {s y : V} : y ∈ shifted S s ↔ y+s ∈ S := by
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rwa [sub_add_cancel]
  · exact fun h => mem_image.mpr ⟨_,h,add_sub_cancel_right _ _⟩

theorem reduce {s v : V} (J A : Finset V) :
    reach (family S s J) A v ↔ reach (fun _ => shifted S s) (A ∩ J) v := by
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨f,fun i hi => ?_,?_⟩
    · obtain ⟨a,b⟩ := mem_inter.mp hi
      simpa only [family,ite_eq_left b] using hf i a
    rw [sum_subset inter_subset_left _ ,he]
    intro i hi hn
    have ho : i ∉ J := fun g => hn (mem_inter.mpr ⟨hi,g⟩)
    simpa [family,ho] using hf i hi
  rintro ⟨f,hf,he⟩
  refine ⟨fun i => if i∈J then f i else 0,?_,?_⟩
  · intro i hi
    by_cases b : i∈J
    · simpa [family,b] using hf i (mem_inter.mpr ⟨hi,b⟩)
    simp [family,b]
  rwa [sum_ite_mem]

theorem two (h : Hyp S) {s v : V} {J : Finset V} (hc : J.card=2) :
    reach (fun _ => shifted S s) J v ↔ v+s+s ∉ S := by
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp hc
  rw [← h.twice]
  constructor
  · rintro ⟨f,hf,he⟩
    rw [sum_pair ne] at he
    exact ⟨_,shift_iff.mp (hf i (by simp)),_,shift_iff.mp (hf j (by simp)),by rw [← he];abel⟩
  · rintro ⟨x,hx,y,hy,he⟩
    refine ⟨fun l => if l=i then x-s else y-s,?_,?_⟩
    · intro l hl
      dsimp only
      split
      · exact shift_iff.mpr (by rwa [sub_add_cancel])
      · exact shift_iff.mpr (by rwa [sub_add_cancel])
    · rw [sum_pair ne,ite_eq_left rfl,ite_eq_right ne.symm]
      calc
        _ = x+y-s-s := by abel
        _ = v := by rw [he];abel

theorem three (h : Hyp S) {s v : V} {J : Finset V} (hc : J.card=3) :
    reach (fun _ => shifted S s) J v ↔ v ≠ -(s+s+s) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < J.card by omega)
  rw [Cyclic.reach_erase hi]
  have hs : (J.erase i).card=2 := by rw [card_erase_of_mem hi,hc]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩ e
    have z : x+s+s=-(y+s) := by
      apply eq_neg_of_add_eq_zero_left
      calc
        _ = x+y+(s+s+s) := by abel
        _ = 0 := by rw [e,neg_add_cancel]
    exact (two h hs).mp hx (by rw [z];exact (h.symm _).mp (shift_iff.mp hy))
  intro he
  have nz : v+(s+s+s) ≠ 0 := fun hn => he (eq_neg_of_add_eq_zero_left hn)
  obtain ⟨a,ha,b,hb,c,hc',eq⟩ := (triple h _).mpr nz
  refine ⟨a+b-s-s,(two h hs).mpr ?_,c-s,shift_iff.mpr (by rwa [sub_add_cancel]),?_⟩
  · rw [sub_add_cancel,sub_add_cancel]
    exact (h.twice _).mp ⟨_,ha,_,hb,rfl⟩
  · calc
      _ = (a+b+c)-(s+s+s) := by abel
      _ = v := by rw [eq,add_sub_cancel_right]
variable [Fintype V]

theorem saturated_three (h : Hyp S) (s : V) {J : Finset V} (hc : J.card=3) :
    saturated (family S s J) univ (-(s+s+s)) := by
  constructor
  · rw [reduce,univ_inter,three h hc]
    simp
  intro i _ u hu
  rw [reduce]
  by_cases hi : i∈J
  · have eq : univ.erase i ∩ J = J.erase i := by ext; simp
    rw [eq,two h (by rw [card_erase_of_mem hi,hc])]
    rw [family,ite_eq_left hi,shift_iff] at hu
    rw [show -(s+s+s)-u+s+s = -(u+s) by abel,← h.symm]
    exact hu
  · have eq : univ.erase i ∩ J = J := by
      ext j
      simp only [mem_inter,mem_erase,mem_univ,and_true]
      exact ⟨And.right,fun a => ⟨fun e => hi (e ▸ a),a⟩⟩
    rw [eq,three h hc]
    simp only [family,ite_eq_right hi,mem_singleton] at hu
    exact fun hh => hu (sub_eq_self.mp hh)

theorem matching_application {m : ℕ} [NeZero m] (hm : 11 ≤ m) {F J : Finset (ZMod m)}
    {s : ZMod m} (h : Hyp F) (inF : s∈F) (adj : s+1 ∈ F)
    (hc : J.card=3) (hj : -1 ∈ J) :
    let a := Construction.change (-(s+s+s))
    let S := family F s J
    Resistant a S 2 ∧ (edges a S).card = m * (m + 3*(F.card-1)) := by
  intro a S
  have one : (1:ZMod m) ≠ 0 := Cyclic.one_not_zero (by omega)
  have z : 0 ∈ shifted F s := shift_iff.mpr (by simpa using inF)
  have step : 1 ∈ shifted F s := shift_iff.mpr (by rwa [add_comm])
  have hz : ∀ i, 0∈S i := by
    intro i
    unfold S family
    split
    · exact z
    simp
  have hsp : special S univ = J := by
    ext i
    by_cases hi : i∈J
    · have u := one_lt_card.mpr ⟨1,step,0,z,one⟩
      simp [special,S,family,hi,u]
    simp [special,S,family,hi]
  have g : ∀ i∈special S univ, AddSubgroup.closure (S i : Set (ZMod m))=⊤ := by
    rw [hsp]
    intro i hi
    rw [show S i=shifted F s from ite_eq_left hi]
    exact Cyclic.gen_one step
  have sum : (∑ i,(S i).card) = m + 3*(F.card-1) := by
    have gt : 0<F.card := card_pos.mpr ⟨s,inF⟩
    have f : ∀ i,(S i).card = 1 + if i∈J then F.card-1 else 0 := by
      intro i
      by_cases hi : i ∈ J
      · simp only [S,family,ite_eq_left hi,shifted,card_image_of_injective F (f:=fun x => x-s) (fun _ _ e => sub_left_inj.mp e)]
        omega
      simp [S,family,hi]
    simp_rw [f]
    rw [sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_one,
      sum_ite_mem,univ_inter,sum_const,smul_eq_mul,hc]
  have hs : saturated S univ (target a) := by
    rw [show target a = _ from Construction.target_change _]
    exact saturated_three h _ hc
  have pp : completePairs a S := Construction.complete _ hz one (by simpa [S,family,hj] using step)
  refine ⟨transfer_special (Equiv.refl _) 0 (fun i ni => Construction.outside _ ni)
    hz hs pp (by rw [ZMod.card];omega) (by rw [hsp,hc]) g,?_⟩
  rw [edges_card,ZMod.card,sum]
end Primrose.SumFree
