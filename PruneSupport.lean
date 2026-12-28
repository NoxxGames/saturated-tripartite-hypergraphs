module

public import PrunePins

@[expose] public section

namespace Primrose.Pruning
open Finset Ten

variable {r : ℕ} {g : T r}

def kept (g : T r) (x y z : Label r) : Prop :=
  member (base g) (allow g) x y z ∧ ¬(y.1 = 0 ∧ z.1 = 0)

def raw (g : T r) (d : Triple r) : Prop :=
  member (base g) (allow g) (rx d.1) (cy d.2.1) (sz d.2.2)
def evenPair (d : Triple r) : Prop := (cy d.2.1).1 = 0 ∧ (sz d.2.2).1 = 0

lemma at_odd (hr : 0 < r) (g : T r) (j : J r) :
    base g (rx (ox j)) = (1,disp g j) ∧ allow g (rx (ox j)) = {0} := by
  cases j with
  | none =>
    change base g 0 = (1,g) ∧ allow g 0 = {0}
    exact ⟨base_zero _,by simp [allow,Ne.symm (u_ne hr),Ne.symm (neg_ne_zero.mpr (u_ne hr))]⟩
  | some z =>
    change base g (1,z) = (1,z) ∧ allow g (1,z) = {0}
    exact ⟨base_nonzero _ (by simp), by simp [allow,u]⟩

lemma at_reg (hr : 0 < r) (g : T r) (i : Reg r) :
    base g (rx (ex i)) = (0,step i) ∧ allow g (rx (ex i)) = {0} := by
  have : Fact (1 < 2*r+1) := ⟨by omega⟩
  have h₀ : step i ≠ 0 := by
    intro h
    have t := v_step i
    rw [h,ZMod.val_zero] at t
    omega
  have h₁ : step i ≠ 1 := by
    intro h
    have t := v_step i
    rw [h,ZMod.val_one] at t
    omega
  have h₂ : step i ≠ -1 := by
    intro h
    have t := v_step i
    rw [h,show (-1:T r).val = 2*r from v_B r] at t
    omega
  change base g (0,step i) = (0,step i) ∧ allow g (0,step i) = {0}
  exact ⟨base_nonzero _ (by simp [h₀]),by simp [allow,u,h₁,h₂]⟩

lemma raw_odd (hr : 0 < r) (g : T r) (j : J r) (y z : Side r) :
    raw g (ox j,y,z) ↔ sz z = (1,disp g j) + cy y := by
  simp only [raw,member,offset,(at_odd hr g j).1,(at_odd hr g j).2,
    mem_singleton,zero_add,sub_eq_iff_eq_add]

lemma raw_reg (hr : 0 < r) (g : T r) (i : Reg r) (y z : Side r) :
    raw g (ex i,y,z) ↔ sz z = (0,step i) + cy y := by
  simp only [raw,member,offset,(at_reg hr g i).1,(at_reg hr g i).2,
    mem_singleton,zero_add,sub_eq_iff_eq_add]

lemma raw_B (hr : 0 < r) (g : T r) (y z : Side r) :
    raw g (B r,y,z) ↔ sz z = -u r + cy y ∨ sz z = cy y := by
  change offset _ (-u r) _ _ ∈ allow g (-u r) ↔ _
  rw [at_B hr,small_mem,offset,base_nonzero _ (neg_ne_zero.mpr (u_ne hr)),
    sub_eq_zero,sub_eq_iff_eq_add,sub_eq_iff_eq_add,add_neg_cancel,sub_eq_zero]

lemma bit_two : (1:ZMod 2) + 1 = 0 := by decide

lemma kept_edge (hr : 0 < r) (g : T r) (e : Edge r) :
    raw g (edge g e) ∧ ¬evenPair (edge g e) := by
  rcases e with (⟨j,i⟩|⟨j,i⟩|⟨i,y⟩) | (y|y) <;>
    simp [edge,core,face,raw_odd hr,raw_reg hr,raw_B hr,evenPair,od,ev,sz,cy,
      u,bit_two,add_comm,sub_eq_add_neg]

/-- Equality of supports, not only an embedding into the residual. -/
theorem retained_iff (hr : 0 < r) (g : T r) (d : Triple r) :
    kept g (rx d.1) (cy d.2.1) (sz d.2.2) ↔ ∃ e, edge g e = d := by
  change raw g d ∧ ¬evenPair d ↔ _
  constructor
  · rcases d with ⟨x,y,z⟩
    rcases x with j | (_|i)
    · change raw g (ox j,y,z) ∧ _ → _
      rw [raw_odd hr]
      rcases y with a | a <;> rcases z with b | b <;>
        simp only [sz,cy,Prod.mk_add_mk,Prod.mk.injEq,add_zero,bit_two] <;> rintro ⟨⟨h,h'⟩,_⟩
      · exact (one_ne_zero h.symm).elim
      · exact ⟨.inl (.inl (j,a)),by simp [edge,core,ox,ev,od,h',add_comm]⟩
      · have ha : out b - disp g j = a := by rw [h',add_sub_cancel_left]
        exact ⟨.inl (.inr (.inl (j,b))),by simp [edge,core,ox,ev,od,ha]⟩
      · exact (one_ne_zero h).elim
    · change raw g (B r,y,z) ∧ _ → _
      rw [raw_B hr]
      rcases y with a | a <;> rcases z with b | b <;>
        simp [-Sum.exists,sz,cy,evenPair,u]
      rintro (h|h)
      · exact ⟨.inr (.inr a),by simp [edge,face,B,od,h,sub_eq_add_neg,add_comm]⟩
      · exact ⟨.inr (.inl a),by simp [edge,face,B,od,h]⟩
    · change raw g (ex i,y,z) ∧ _ → _
      rw [raw_reg hr]
      rcases y with a | a <;> rcases z with b | b <;>
        simp [-Sum.exists,sz,cy,evenPair]
      intro h
      exact ⟨.inl (.inr (.inr (i,a))),by simp [edge,core,ex,od,h,add_comm]⟩
  · rintro ⟨e,rfl⟩
    exact kept_edge hr g e

lemma B_live (hr : 0 < r) : -u r ∉ pins r := by
  have h : rx (B r) ∈ univ \ pins r := by rw [survivedX hr]; exact mem_image_of_mem _ (mem_univ _)
  exact (mem_sdiff.mp h).2

lemma A_used (hr : 0 < r) : u r ∈ pins r := by
  let j : Fin r := ⟨r-1,by omega⟩
  have h : 2*r-1-2*j.val = 1 := by dsimp [j]; omega
  exact mem_image.mpr ⟨j,mem_univ _,by simp [px,h,u]⟩


end Primrose.Pruning
