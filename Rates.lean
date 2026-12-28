module

public import Axis

@[expose] public section

namespace Primrose.Slack
open Finset
variable {n s r M D : ℕ} {t c z : ℚ} {e : Bool}

theorem row_safety (h : Enough n s r e) (ht : 0 ≤ t) (hM : M ≤ s)
    (cost : Cost t c 1 (height s r) (height s r) (beta s) (height s r) (height s r) M 0 z) :
    Safe n t c 1 (beta s) z ∧ (c = 0 → 0 ≤ z) := by
  obtain ⟨h1,h2⟩ := row_est h
  have hv := height_ge s r
  have hb := bpos s
  have m : (M:ℚ) ≤ s := by exact_mod_cast hM
  have him := mul_le_mul_of_nonneg_right m (show 0 ≤ 1+2*height s r by linarith)
  have hsm := mul_le_mul_of_nonneg_right m (show 0 ≤ beta s+2*height s r by linarith)
  unfold Cost at cost
  dsimp only at cost
  have ans : Safe n t c 1 (beta s) z := by
    apply safe_of (D:= (↑(0:ℕ):ℚ)) ht cost (by norm_num)
    · push_cast; linarith only [him,h1]
    · push_cast; linarith only [hsm,h2]
  refine ⟨ans,fun h0 => ?_⟩
  simpa [h0] using cost.1

theorem cost_normal (h : Enough n s r e) (hr : r ≤ s) (ht : 0 ≤ t)
    (hD : D ≤ 1) (hFalse : e=false → D=0) (hM : M ≤ s)
    (cost : Cost t c 1 1 (height s r) 1 (beta s) (height s r) M D z) :
    Safe n t c 1 1 z := by
  obtain ⟨h1,h2⟩ := ordinary_est h hr hD hFalse
  have hv := height_ge s r
  have hb := bpos s
  have m : (M:ℚ) ≤ s := by exact_mod_cast hM
  have him := mul_le_mul_of_nonneg_right m (show 0 ≤ 2+height s r by linarith)
  have hsm := mul_le_mul_of_nonneg_right m (show 0 ≤ 1+beta s+height s r by linarith)
  unfold Cost at cost
  apply safe_of ht cost (by exact_mod_cast hD)
  · linarith only [h1,him]
  · linarith only [h2,hsm]

theorem cost_tall (h : Enough n s r e) (hr : r ≠ 0) (ht : 0 ≤ t)
    (hM : M ≤ s+1)
    (cost : Cost t c (height s r) 1 (height s r) (height s r) (beta s) (height s r) M 0 z) :
    Safe n t c (height s r) (height s r) z := by
  obtain ⟨h1,h2⟩ := tall_est h hr
  have hv := height_ge s r
  have hb := bpos s
  have m : (M:ℚ) ≤ s+1 := by exact_mod_cast hM
  have him := mul_le_mul_of_nonneg_right m (show 0 ≤ height s r+1+height s r by linarith)
  have hsm := mul_le_mul_of_nonneg_right m (show 0 ≤ height s r+beta s+height s r by linarith)
  unfold Cost at cost
  apply safe_of (D:= (↑(0:ℕ):ℚ)) ht cost (by norm_num)
  · push_cast; linarith only [h1,him]
  · push_cast; linarith only [h2,hsm]

open Classical in
noncomputable def cap (s r : ℕ) (good : Prop) : ℚ :=
  if r=0 ∨ good then 1 else height s r

lemma cap_bounds (s r : ℕ) (good : Prop) : 1 ≤ cap s r good ∧ cap s r good ≤ height s r := by
  unfold cap
  split <;> simp [height_ge]

lemma side_safety {g : Prop} (h : Enough n s r e) (hr : r ≤ s) (ht : 0 ≤ t)
    (hMD : M+D ≤ s+1) (hD : D ≤ 1) (hFalse : e=false → D=0)
    (hM : r=0 → M ≤ s) (dg : D ≠ 0 ↔ g)
    (cost : Cost t c (cap s r g) 1 (height s r) (cap s r g) (beta s) (height s r) M D z) :
    Safe n t c (cap s r g) (cap s r g) z := by
  by_cases h0 : r = 0 ∨ g
  · rw [cap,ite_eq_left h0] at cost ⊢
    apply cost_normal h hr ht hD hFalse _ cost
    rcases h0 with h0|h0
    · exact hM h0
    have := dg.mpr h0
    omega
  rw [cap,ite_eq_right h0] at cost ⊢
  have hz : D = 0 := by
    by_contra ne
    exact h0 (Or.inr (dg.mp ne))
  rw [hz] at cost
  exact cost_tall h (fun r0 => h0 (Or.inl r0)) ht (by omega) cost

end Primrose.Slack
