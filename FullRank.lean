module

public import Margins
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Primrose.Slack
open Finset Balance
variable {I V : Type}
variable {X : Finset I} {Y Z : Finset V} {H : I → V → V → Prop} {n : ℕ}

section
variable [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V] [Nonempty V]
  {l v : vec I V}

/-- Any rational table on the remaining complete box can be replaced by
a signed rational table on just the surviving neutral edges, preserving all margins. -/
theorem Control.lift (h : Control H X Y Z n l v) (hx : X.card=n)
    (hy : Y.card=n) (hz : Z.card=n) (hn : 0<n) (D : Table I V) :
    ∃ w : Table I V,
    (∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, ¬H i j k → w i j k = 0) ∧
    (∀ i ∈ X, margin X Y Z w (row i) = margin X Y Z D (row i)) ∧
    (∀ j ∈ Y, margin X Y Z w (col j) = margin X Y Z D (col j)) ∧
    (∀ k ∈ Z, margin X Y Z w (symb k) = margin X Y Z D (symb k)) := by
  classical
  obtain ⟨p,hp⟩ := h.solve (margin X Y Z D)
  obtain ⟨unit,hu,h1,h2,h3⟩ := h.weights hx hy hz hn (E:=H) (fun _ _ _ e => e)
  let A := ∑ i ∈ X, p (row i)
  let B := ∑ j ∈ Y, p (col j)
  let C := ∑ k ∈ Z, p (symb k)
  have E1 : ∀ i ∈ X, margin X Y Z (pay H p - D) (row i) = B+C := by
    intro i hi
    have g : applyOp H X Y Z n p (row i) = margin X Y Z D (row i) := congrFun hp (row i)
    rw [row,applyOp,ite_eq_left hi] at g
    unfold B C
    rw [margin_sub,row,← g,row]
    abel
  have E2 : ∀ j ∈ Y, margin X Y Z (pay H p - D) (col j) = A+C := by
    intro j hj
    have g : applyOp H X Y Z n p (col j) = margin X Y Z D (col j) := congrFun hp (col j)
    rw [col,applyOp,ite_eq_left hj] at g
    unfold A C
    rw [margin_sub,col,← g,col]
    abel
  have E3 : ∀ k ∈ Z, margin X Y Z (pay H p - D) (symb k) = A+B := by
    intro k hk
    have g : applyOp H X Y Z n p (symb k) = margin X Y Z D (symb k) := congrFun hp (symb k)
    rw [symb,applyOp,ite_eq_left hk] at g
    unfold A B
    rw [margin_sub,symb,← g,symb]
    abel
  obtain ⟨eq2,eq3⟩ := common hx hy hz hn _ _ _ _ E1 E2 E3
  refine ⟨pay H p - (B+C) • unit,?_,?_,?_,?_⟩
  · intro i hi j hj k hk bad
    simp [pay,bad,(hu i hi j hj k hk).2 bad]
  · intro i hi
    have ed := E1 i hi
    rw [margin_sub] at ed
    have u : margin X Y Z unit (row i) = 1 := h1 i hi
    rw [margin_sub,margin_smul,u,mul_one,← ed,sub_sub_cancel]
  · intro j hj
    have ed := E2 j hj
    rw [margin_sub] at ed
    have u : margin X Y Z unit (col j) = 1 := h2 j hj
    rw [margin_sub,margin_smul,u,mul_one,eq2,← ed,sub_sub_cancel]
  · intro k hk
    have ed := E3 k hk
    rw [margin_sub] at ed
    have u : margin X Y Z unit (symb k) = 1 := h3 k hk
    rw [margin_sub,margin_smul,u,mul_one,eq3,← ed,sub_sub_cancel]
end

section
variable {W : Type} [AddCommGroup W] [Module ℚ W]
def assemble (X : Finset I) (Y Z : Finset V)
    (w : Table I V) (f : I → W) (g h : V → W) : W :=
  ∑ i ∈ X, ∑ j ∈ Y, ∑ k ∈ Z, w i j k • (f i + g j + h k)

theorem split_sum (w : Table I V) (f : I → W) (g h : V → W) :
    assemble X Y Z w f g h =
    (∑ i ∈ X, margin X Y Z w (row i) • f i) +
    (∑ j ∈ Y, margin X Y Z w (col j) • g j) +
    (∑ k ∈ Z, margin X Y Z w (symb k) • h k) := by
  have h2 : (∑ i ∈ X, ∑ j ∈ Y, ∑ k ∈ Z,w i j k • g j) =
      ∑ j ∈ Y, margin X Y Z w (col j) • g j := by
    rw [sum_comm]
    simp only [margin,col,sum_smul]
  have h3 : (∑ i ∈ X, ∑ j ∈ Y, ∑ k ∈ Z,w i j k • h k) =
      ∑ k ∈ Z, margin X Y Z w (symb k) • h k := by
    simp only [margin,symb,sum_smul]
    rw [sum_comm (s:=Z)]
    apply sum_congr rfl
    intro i _
    exact sum_comm
  simp only [assemble,smul_add,sum_add_distrib,h2,h3]
  simp only [row,margin,col,symb,sum_smul]

variable [Fintype I] [Fintype V] [Nonempty V] [DecidableEq I] [DecidableEq V]
  {l v : vec I V}
theorem Control.complete (ctrl : Control H X Y Z n l v)
    (hx : X.card=n) (hy : Y.card=n) (hz : Z.card=n) (hn : 0<n)
    (f : I → W) (g h : V → W)
    (kill : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, H i j k → f i+g j+h k=0)
    (i : I) (hi : i ∈ X) (j : V) (hj : j ∈ Y) (k : V) (hk : k ∈ Z) :
    f i+g j+h k=0 := by
  let D : Table I V := fun a b c =>
    if a=i then (if b=j then (if c=k then 1 else 0) else 0) else 0
  obtain ⟨w,supp,h₁,h₂,h₃⟩ := ctrl.lift hx hy hz hn D
  have ze : assemble X Y Z w f g h = 0 := by
    apply sum_eq_zero
    intro a ha
    apply sum_eq_zero
    intro b hb
    apply sum_eq_zero
    intro c hc
    by_cases hh : H a b c
    · rw [kill a ha b hb c hc hh,smul_zero]
    rw [supp a ha b hb c hc hh,zero_smul]
  have eq : assemble X Y Z w f g h = assemble X Y Z D f g h := by
    rw [split_sum,split_sum]
    congr 1
    · congr 1
      · exact sum_congr rfl (fun a ha => by rw [h₁ a ha])
      · exact sum_congr rfl (fun b hb => by rw [h₂ b hb])
    · exact sum_congr rfl (fun c hc => by rw [h₃ c hc])
  rw [eq] at ze
  unfold assemble at ze
  rw [sum_eq_single_of_mem i hi] at ze
  · rw [sum_eq_single_of_mem j hj] at ze
    · rw [sum_eq_single_of_mem k hk] at ze
      · simpa [D] using ze
      intro y _ ne
      simp [D,ne]
    intro y _ ne
    simp [D,ne]
  intro x _ ne
  simp [D,ne]
end
end Primrose.Slack
