module

public import PruneIncidence

@[expose] public section

/-! Normal form in the universal presentation with all columns and symbols
retained and no edges on B. We keep an independent coordinate H on the
isolated physical vertex B. Symbols have the negative orientation here. -/
namespace Primrose.Pruning
open Finset

variable {r : ℕ} {W : Type} [AddCommGroup W]

def prices (g : T r) (U V A H : W) (χ : T r →+ W) : Node r → W
  | .inl (.inl j) => U + χ (disp g j)
  | .inl (.inr none) => H
  | .inl (.inr (some i)) => U + V - A + χ (step i)
  | .inr (.inl (.inl i)) => V + χ (win i)
  | .inr (.inl (.inr y)) => A + χ y
  | .inr (.inr (.inl i)) => -(U + A + χ (out i))
  | .inr (.inr (.inr z)) => -(U + V + χ z)

lemma prices_core (g : T r) (U V A H : W) (χ : T r →+ W) (e : Core r) :
    cost (prices g U V A H χ) (core g e) = 0 := by
  rcases e with ⟨j,i⟩ | (⟨j,i⟩ | ⟨j,i⟩) <;>
    simp only [cost,core,X,Y,Z,ox,ex,ev,od,prices,map_add,map_sub] <;> abel

lemma prices_id (g : T r) (U V A H : W) (χ : T r →+ W) (y : T r) :
    cost (prices g U V A H χ) (face (.inl y)) = H - (U + V - A) := by
  simp only [cost,face,X,Y,Z,B,od,prices]
  abel

lemma prices_shift (g : T r) (U V A H : W) (χ : T r →+ W) (y : T r) :
    cost (prices g U V A H χ) (face (.inr y)) = H - (U + V - A) + χ 1 := by
  simp only [cost,face,X,Y,Z,B,od,prices,map_sub]
  abel

lemma cyclic_difference (s : T r → W) (d : W) (h : ∀ z, s (z+1) = s z + d) :
    ∃ χ : T r →+ W, ∀ z, s z = s 0 + χ z := by
  have hnat (n : ℕ) (z : T r) : s (z+n) = s z + n • d := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,← add_assoc,h,ih,succ_nsmul,add_assoc]
  have hadd (x y : T r) : s (x+y) - s 0 = (s x - s 0) + (s y - s 0) := by
    have h₁ := hnat y.val x
    have h₂ := hnat y.val 0
    rw [ZMod.natCast_zmod_val] at h₁ h₂
    rw [zero_add] at h₂
    rw [h₁]
    conv_rhs => rhs; lhs; rw [h₂]
    abel
  exact ⟨AddMonoidHom.mk' (fun x => s x - s 0) hadd, fun z => by
    change s z = s 0 + (s z - s 0)
    abel⟩

/-- Two consecutive surviving even columns determine the common cyclic
increment. A surviving even symbol at 0 then determines all odd columns. -/
theorem normal_form (hr : 0 < r) (g : T r) (p : Node r → W)
    (h : ∀ e, cost p (core g e) = 0) :
    ∃ (U V A H : W) (χ : T r →+ W), p = prices g U V A H χ := by
  let s := fun z => -p (Z (od z))
  let i₁ : I r := ⟨1,by omega⟩
  have hx (j : J r) (i : I r) : p (X (ox j)) + p (Y (ev i)) = s (win i + disp g j) :=
    eq_neg_of_add_eq_zero_left (h (.inl (j,i)))
  have hy (j : J r) (i : I r) :
      p (X (ox j)) + p (Y (od (out i - disp g j))) = -p (Z (ev i)) :=
    eq_neg_of_add_eq_zero_left (h (.inr (.inl (j,i))))
  have hz (i : Reg r) (y : T r) :
      p (X (ex i)) + p (Y (od y)) = s (y + step i) :=
    eq_neg_of_add_eq_zero_left (h (.inr (.inr (i,y))))
  have hw : win i₁ = win (0 : I r) + 1 := by simp [win,i₁]
  have ho : out i₁ = 0 := by simp [out_eq,i₁]
  have hd (z : T r) : s (z+1) = s z + (p (Y (ev i₁)) - p (Y (ev (0:I r)))) := by
    let j : J r := some (z - win (0:I r))
    have h₀ : win (0:I r) + disp g j = z := by change _ + (z - _) = _; abel
    have h₁ : win i₁ + disp g j = z + 1 := by rw [hw,add_right_comm,h₀]
    have e₀ := hx j 0
    have e₁ := hx j i₁
    rw [h₀] at e₀
    rw [h₁] at e₁
    rw [← e₀,← e₁]
    abel
  obtain ⟨χ,hs⟩ := cyclic_difference s _ hd
  let U := p (X (ox (some 0)))
  let V := s 0 - U
  let A := p (Y (od 0))
  have hS (z : T r) : s z = U + V + χ z := by
    rw [hs z]
    dsimp only [V]
    abel
  have hv (i : I r) : p (Y (ev i)) = V + χ (win i) := by
    have t := hx (some 0) i
    change U + _ = s (win i + 0) at t
    rw [add_zero,hS,add_assoc] at t
    exact add_left_cancel t
  have hu (j : J r) : p (X (ox j)) = U + χ (disp g j) := by
    apply add_right_cancel (b := p (Y (ev (0:I r))))
    rw [hx,hS,map_add,hv]
    abel
  have he (i : I r) : -p (Z (ev i)) = U + p (Y (od (out i))) := by
    simpa only [disp,Option.getD_some,sub_zero] using (hy (some 0) i).symm
  have ha (y : T r) : p (Y (od y)) = A + χ y := by
    have t := hy (some (-y)) i₁
    rw [he,hu,ho] at t
    change U + χ (-y) + p (Y (od (0 - -y))) = U + A at t
    rw [zero_sub,neg_neg,map_neg] at t
    apply add_left_cancel (a := U + -χ y)
    rw [t]
    abel
  refine ⟨U,V,A,p (X (B r)),χ,?_⟩
  funext v
  rcases v with (j|(_|i)) | ((i|y)|(i|z))
  · exact hu j
  · rfl
  · change p (X (ex i)) = U + V - A + χ (step i)
    apply add_right_cancel (b := p (Y (od (0:T r))))
    rw [hz,zero_add,hS]
    dsimp only [A]
    abel
  · exact hv i
  · exact ha y
  · exact neg_eq_iff_eq_neg.mp ((he i).trans (by rw [ha,add_assoc]))
  · exact neg_eq_iff_eq_neg.mp (hS z)

lemma zero_of_one (χ : T r →+ W) (h : χ 1 = 0) : χ = 0 := by
  ext y
  have hy : y.val • (1:T r) = y := by simp
  rw [← hy,map_nsmul,h,smul_zero]
  rfl

theorem retained_normal_form (hr : 0 < r) (g : T r) (p : Node r → W) :
    (∀ e, cost p (edge g e) = 0) ↔
      ∃ U V A, p = prices g U V A (U+V-A) 0 := by
  constructor
  · intro h
    obtain ⟨U,V,A,H,χ,rfl⟩ := normal_form hr g p (fun e => h (.inl e))
    have h₁ : cost (prices g U V A H χ) (face (.inl 0)) = 0 := h (.inr (.inl 0))
    have h₂ : cost (prices g U V A H χ) (face (.inr 0)) = 0 := h (.inr (.inr 0))
    rw [prices_id,sub_eq_zero] at h₁
    rw [prices_shift,h₁,sub_self,zero_add] at h₂
    exact ⟨U,V,A,by rw [h₁,zero_of_one χ h₂]⟩
  · rintro ⟨U,V,A,rfl⟩ (e|(y|y))
    · exact prices_core ..
    · exact (prices_id ..).trans (sub_self _)
    · rw [edge,Sum.elim_inr,prices_shift,sub_self,zero_add]
      rfl

end Primrose.Pruning
