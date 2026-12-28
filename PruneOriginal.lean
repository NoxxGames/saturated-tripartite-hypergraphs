module

public import PruneMass
public import CyclicRows
public import General

@[expose] public section

/-! The saturated original chart on the actual group labels. -/
namespace Primrose.Pruning
open Finset Ten

variable {r : ℕ} {g : T r}

def u (r : ℕ) : Label r := (0,1)
def L (g : T r) : Label r := (0,-g)
def small (r : ℕ) : Finset (Label r) := {0,u r}
def base (g : T r) := Construction.change (L g)
def allow (g : T r) (x : Label r) : Finset (Label r) :=
  if x = u r then Cyclic.finalRow (L g) (small r)
  else if x = -u r then small r else {0}

lemma u_ne (hr : 0 < r) : u r ≠ 0 := fun h => one_ne hr (congrArg Prod.snd h)
lemma u_neg (hr : 0 < r) : u r ≠ -u r := by
  intro h
  have e : (1:T r) = -1 := congrArg Prod.snd h
  have hh : (2:T r) = 0 := by rw [show (2:T r) = 1+1 by ring,← sub_neg_eq_add,← e,sub_self]
  have h₀ := two_r r
  rw [hh,zero_mul] at h₀
  exact one_ne hr (neg_eq_zero.mp h₀.symm)

lemma small_mem {x : Label r} : x ∈ small r ↔ x = 0 ∨ x = u r := by simp [small]
lemma at_B (hr : 0 < r) (g : T r) : allow g (-u r) = small r := by
  simp [allow,(u_neg hr).symm]

lemma allow_zero (hr : 0 < r) (hg : Valid g) (x : Label r) : 0 ∈ allow g x := by
  unfold allow
  split_ifs
  · rw [Cyclic.final_mem,sub_zero,small_mem]
    exact not_or.mpr ⟨fun h => (miss hr hg).1 (congrArg Prod.snd h),
      fun h => (miss hr hg).2 (congrArg Prod.snd h)⟩
  · exact small_mem.mpr (.inl rfl)
  · exact mem_singleton_self _

lemma sum_label (r : ℕ) : (∑ x : Label r, x) = (1,0) := by
  have hs : (∑ x : ZMod 2, x) = 1 := by decide
  rw [Fintype.sum_prod_type]
  apply Prod.ext
  · rw [Prod.fst_sum]
    simp only [Prod.fst_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    have h : (2:ZMod 2) = 0 := by decide
    simp [h,hs]
  · simp only [Prod.snd_sum,sum_T,sum_const_zero]

lemma base_zero (g : T r) : base g 0 = (1,g) := by
  rw [base,Construction.change,Function.update_self,sum_label]
  exact Prod.ext (show -(0:ZMod 2) - 1 = 1 by decide) (by simp [L])

lemma base_nonzero (g : T r) {x : Label r} (hx : x ≠ 0) : base g x = x :=
  Construction.outside _ hx

lemma target_base (g : T r) : target (base g) = L g := Construction.target_change _

lemma reach_single {S : Finset (Label r)} (hi : -u r ∈ S)
    (hb : allow g (-u r) = small r)
    (h : ∀ x ∈ S.erase (-u r), allow g x = {0}) (z : Label r) :
    reach (allow g) S z ↔ z ∈ small r := by
  rw [Cyclic.reach_erase hi,hb]
  constructor
  · rintro ⟨x,⟨f,hf,rfl⟩,y,hy,he⟩
    have hs : ∑ j ∈ S.erase (-u r), f j = 0 := by
      apply sum_eq_zero
      intro j hj
      have t := hf j hj
      rwa [h j hj,mem_singleton] at t
    rw [hs,zero_add] at he
    exact he ▸ hy
  · intro hz
    exact ⟨0,Pivot.zero_choice fun x hx => by simp [h x hx],z,hz,zero_add _⟩

theorem saturated_start (hr : 0 < r) (hg : Valid g) :
    physicalSaturated (base g) (allow g) ∧ completePairs (base g) (allow g) := by
  refine ⟨?_,Construction.complete (L g) (allow_zero hr hg) (u_ne hr)
    (by rw [at_B hr]; exact small_mem.mpr (.inr rfl))⟩
  rw [Displacement.actual_saturation rfl,target_base]
  have rest (x : Label r) (hx : x ∈ (univ.erase (u r)).erase (-u r)) :
      allow g x = {0} := by
    simp only [mem_erase] at hx
    simp [allow,hx.1,hx.2.1]
  have hB : -u r ∈ univ.erase (u r) := mem_erase.mpr ⟨(u_neg hr).symm,mem_univ _⟩
  refine Cyclic.append_complement (mem_univ (u r)) (by simp [allow])
    (reach_single hB (at_B hr _) rest) ?_
  intro x hx a ha
  by_cases he : x = -u r
  · subst x
    rw [at_B hr]
    simpa only [zero_add] using ha 0 (Pivot.zero_choice fun i _ => allow_zero hr hg i)
  · rw [rest _ (mem_erase.mpr ⟨he,hx⟩),mem_singleton]
    have hin : -u r ∈ (univ.erase (u r)).erase x := mem_erase.mpr ⟨Ne.symm he,hB⟩
    have hh (v : Label r) (hv : v ∈ small r) : v + a ∈ small r := by
      apply ha
      exact (reach_single hin (at_B hr g) (fun i hi =>
        rest _ (mem_erase.mpr ⟨(mem_erase.mp hi).1,
          mem_of_mem_erase (mem_of_mem_erase hi)⟩)) v).mpr hv
    have ha₀ := hh 0 (small_mem.mpr (.inl rfl))
    rw [zero_add,small_mem] at ha₀
    rcases ha₀ with h|rfl
    · exact h
    have ha₁ := hh (u r) (small_mem.mpr (.inr rfl))
    rw [small_mem] at ha₁
    exact ha₁.elim (fun e => False.elim (u_neg hr (eq_neg_of_add_eq_zero_left e)))
      (fun e => add_left_cancel (e.trans (add_zero _).symm))


end Primrose.Pruning
