module

public import PruneRank

@[expose] public section

/-! The two other integral presentations in the proofs. Removing a vertex
is represented by killing its basis vector as well as deleting its edges. -/
namespace Primrose.Pruning
open Finset
variable {r : ℕ} {g : T r} {W : Type} [AddCommGroup W]

def withoutB (g : T r) : Submodule ℤ (Node r → ℤ) :=
  LinearMap.range (inc ℤ (core g)) ⊔ Submodule.span ℤ {atom ℤ (X (B r))}

def restored (g : T r) (d : Triple r) : Submodule ℤ (Node r → ℤ) :=
  LinearMap.range (inc ℤ (edge g)) ⊔ Submodule.span ℤ {column ℤ d}

abbrev Mixed (r : ℕ) := Free ℤ × T r

def mixed (g : T r) : Node r → Mixed r :=
  prices g (f₁ ℤ,0) (f₂ ℤ,0) (f₃ ℤ,0) 0 (AddMonoidHom.inr _ _)

def readMixed (U V A : W) (χ : T r →+ W) : Mixed r →ₗ[ℤ] W :=
  (AddMonoidHom.mk' (fun z : Mixed r => unpack ℤ U V A z.1 + χ z.2)
    (by intros; simp; abel)).toIntLinearMap

lemma read_mixed (g : T r) (U V A : W) (χ : T r →+ W) (v : Node r) :
    readMixed U V A χ (mixed g v) = prices g U V A 0 χ v := by
  have ha (x : Free ℤ) (z : T r) :
      readMixed U V A χ (x,z) = unpack ℤ U V A x + χ z := rfl
  have he : (readMixed U V A χ).toAddMonoidHom.comp (AddMonoidHom.inr _ _) = χ := by
    ext z
    change readMixed U V A χ (0,z) = _
    rw [ha,map_zero,zero_add]
  rw [mixed,map_price,he,map_zero,ha,ha,ha]
  simp [f₁,f₂,f₃,unpack]

lemma mixed_onto (g : T r) : Function.Surjective (evalL ℤ (mixed g)) := by
  rintro ⟨⟨a,b,c⟩,z⟩
  let y := fun x : T r => atom ℤ (Y (od x))
  refine ⟨a • atom ℤ (X (ox (some 0))) + b • (atom ℤ (Y (ev 0)) - (y (win 0) - y 0)) +
    c • y 0 + (y z - y 0),?_⟩
  simp only [y,map_add,map_sub,map_zsmul,eval_atom,mixed,X,Y,ox,ev,od,prices,disp,Option.getD_some]
  simp [f₁,f₂,f₃]

lemma kill_inc {E : Type} [Fintype E] (P : E → Triple r) (p : Node r → W)
    (h : ∀ e, cost p (P e) = 0) : LinearMap.range (inc ℤ P) ≤ LinearMap.ker (evalL ℤ p) := by
  rintro _ ⟨w,rfl⟩
  rw [LinearMap.mem_ker,eval_inc]
  exact sum_eq_zero fun i _ => by rw [h,smul_zero]

theorem omitted_cokernel (hr : 0 < r) (g : T r) :
    Nonempty (((Node r → ℤ) ⧸ withoutB g) ≃ₗ[ℤ] ((ℤ × ℤ × ℤ) × T r)) := by
  apply present _ (mixed g) _ (mixed_onto g)
  · let N := withoutB g
    let p := fun v => N.mkQ (atom ℤ v)
    have he : p (X (B r)) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    obtain ⟨U,V,A,H,χ,h⟩ := normal_form hr g p (range_law _ _ le_sup_left)
    rw [h] at he
    change H = 0 at he
    subst H
    exact ⟨readMixed U V A χ,fun v => (congrFun h v).trans (read_mixed g U V A χ v).symm⟩
  · apply sup_le (kill_inc _ _ (fun _ => prices_core ..))
    rw [Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker,eval_atom]
    rfl

abbrev Two := ℤ × ℤ × ZMod 2
def tU : Two := (1,0,0)
def tV : Two := (0,1,1)
def tA : Two := (0,1,0)

def after (g : T r) := prices g tU tV tA (tU+tV-tA) 0

lemma removed_cost (hr : 0 < r) {d : Triple r} (hd : raw g d) (he : evenPair d)
    (U V A : W) : cost (prices g U V A (U+V-A) 0) d = (V-A)+(V-A) := by
  obtain ⟨(_|x),i,j,rfl⟩ := even_shape hr hd he <;>
    simp [cost,prices,X,Y,Z,ev] <;> abel

lemma double_lift (x : W) (h : x+x = 0) : ∃ f : ZMod 2 →+ W, f 1 = x := by
  let f := AddMonoidHom.mk' (fun k : ℤ => k • x) (by intros; rw [add_smul])
  have hf : f (↑(2:ℕ)) = 0 := by
    change ((2:ℕ):ℤ) • x = 0
    rw [show ((2:ℕ):ℤ) = 2 from rfl,two_smul]
    exact h
  refine ⟨ZMod.lift 2 ⟨f,hf⟩,?_⟩
  rw [← Int.cast_one (R:=ZMod 2),ZMod.lift_coe]
  change (1:ℤ) • x = x
  exact one_smul _ _

def readTwo (U A : W) (ψ : ZMod 2 →+ W) : Two →ₗ[ℤ] W :=
  (AddMonoidHom.mk' (fun z : Two => z.1 • U + z.2.1 • A + ψ z.2.2)
    (by intros; simp [add_smul]; abel)).toIntLinearMap

lemma after_onto (g : T r) : Function.Surjective (evalL ℤ (after g)) := by
  rintro ⟨a,b,z⟩
  refine ⟨a • atom ℤ (X (ox (some 0))) + b • atom ℤ (Y (od 0)) +
    (z.val:ℤ) • (atom ℤ (Y (ev 0)) - atom ℤ (Y (od 0))),?_⟩
  simp only [map_add,map_sub,map_zsmul,eval_atom,after,X,Y,ox,ev,od,prices]
  simp [tU,tV,tA]

theorem restored_cokernel (hr : 0 < r) {d : Triple r} (hd : raw g d) (he : evenPair d) :
    Nonempty (((Node r → ℤ) ⧸ restored g d) ≃ₗ[ℤ] (ℤ × ℤ × ZMod 2)) := by
  apply present _ (after g) _ (after_onto g)
  · let N := restored g d
    let p := fun v => N.mkQ (atom ℤ v)
    have hc : cost p d = 0 := by
      unfold cost p
      rw [← map_add,← map_add]
      exact (Submodule.Quotient.mk_eq_zero N).mpr
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    obtain ⟨U,V,A,h⟩ := (retained_normal_form hr g p).mp (range_law _ _ le_sup_left)
    rw [h,removed_cost hr hd he] at hc
    obtain ⟨ψ,hψ⟩ := double_lift _ hc
    let f := readTwo U A ψ
    have hu : f tU = U := by change (1:ℤ) • U + (0:ℤ) • A + ψ 0 = _; simp
    have ha : f tA = A := by change (0:ℤ) • U + (1:ℤ) • A + ψ 0 = _; simp
    have hv : f tV = V := by change (0:ℤ) • U + (1:ℤ) • A + ψ 1 = _; simp [hψ]
    refine ⟨f,fun v => (congrFun h v).trans ?_⟩
    rw [after,map_price,map_sub,map_add,hu,ha,hv]
    simp
  · apply sup_le (kill_inc _ _ ((retained_normal_form hr g _).mpr ⟨_,_,_,rfl⟩))
    rw [Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker,eval_column,removed_cost hr hd he]
    exact show (tV-tA)+(tV-tA) = 0 by decide



end Primrose.Pruning
