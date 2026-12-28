module

public import PruneBoard

@[expose] public section

/-! Unsigned vertex margins over any commutative ring. The dual test for
integral solvability uses the quotient by the image, with arbitrary abelian
groups as targets. In particular it sees the finite cyclic obstruction. -/
namespace Primrose.Pruning
open Finset

variable {r : ℕ} {K : Type} [CommRing K] {E : Type} [Fintype E]
variable {W : Type} [AddCommGroup W]

def atom (K : Type) [CommRing K] (v : Node r) : Node r → K := Pi.single v 1
def column (K : Type) [CommRing K] (d : Triple r) : Node r → K :=
  atom K (X d.1) + atom K (Y d.2.1) + atom K (Z d.2.2)

def inc (K : Type) [CommRing K] (P : E → Triple r) : (E → K) →ₗ[K] Node r → K where
  toFun w := ∑ e, w e • column K (P e)
  map_add' := by intros; simp [add_smul,sum_add_distrib]
  map_smul' := by intros; simp [mul_smul,smul_sum]

def cost (p : Node r → W) (d : Triple r) : W :=
  p (X d.1) + p (Y d.2.1) + p (Z d.2.2)

def UnitMargins (P : E → Triple r) (w : E → K) : Prop := inc K P w = 1

def assemble (b : PairB r → K) (u : Core r → K) : Edge r → K := Sum.elim u b

def Extends (g : T r) (b : PairB r → K) : Prop :=
  ∃ u : Core r → K, UnitMargins (edge g) (assemble b u)

def subtotal (b : PairB r → K) : K := ∑ y, b (.inl y)

lemma inc_apply (P : E → Triple r) (w : E → K) (v : Node r) :
    inc K P w v = ∑ e, w e * column K (P e) v := by
  change (∑ e, w e • column K (P e)) v = _
  exact Finset.sum_apply v univ (fun e => w e • column K (P e))

lemma inc_single [DecidableEq E] (P : E → Triple r) (e : E) :
    inc K P (Pi.single e 1) = column K (P e) := by
  change (∑ i, (Pi.single e (1:K) : E → K) i • column K (P i)) = _
  simp [Pi.single_apply,ite_smul]

lemma inc_split (g : T r) (b : PairB r → K) (u : Core r → K) :
    inc K (edge g) (assemble b u) = inc K (core g) u + inc K face b := by
  change (∑ e, assemble b u e • column K (edge g e)) = _
  rw [Fintype.sum_sum_type]
  rfl

lemma extends_iff (g : T r) (b : PairB r → K) :
    Extends g b ↔ (1 - inc K face b) ∈ LinearMap.range (inc K (core g)) := by
  simp only [Extends,UnitMargins,inc_split,LinearMap.mem_range,eq_sub_iff_add_eq]

lemma unit_expand (K : Type) [CommRing K] (r : ℕ) :
    (1 : Node r → K) = ∑ v, atom K v := by
  funext v
  simp [atom,Pi.single_apply]

lemma expand (m : Node r → K) : m = ∑ v, m v • atom K v := by
  funext i
  simp [atom,Pi.single_apply,mul_ite]

def value (p : Node r → W) : (Node r → ℤ) →+ W :=
  AddMonoidHom.mk' (fun m => ∑ v, m v • p v)
    (by intros; simp [add_smul,sum_add_distrib])

@[simp] lemma value_atom (p : Node r → W) (v : Node r) : value p (atom ℤ v) = p v := by
  change (∑ i, atom ℤ v i • p i) = _
  simp only [atom,Pi.single_apply,ite_smul,one_smul,zero_smul,sum_ite_eq',mem_univ,ite_true]

lemma value_one (p : Node r → W) : value p 1 = ∑ v, p v := by
  simp [value]

lemma value_inc (p : Node r → W) (P : E → Triple r) (w : E → ℤ) :
    value p (inc ℤ P w) = ∑ e, w e • cost p (P e) := by
  change value p (∑ e, w e • column ℤ (P e)) = _
  simp only [map_sum,map_zsmul,column,map_add,value_atom,cost]

lemma in_range_iff (P : E → Triple r) (m : Node r → ℤ) :
    m ∈ LinearMap.range (inc ℤ P) ↔
      ∀ {A : Type} [AddCommGroup A] (p : Node r → A),
        (∀ e, cost p (P e) = 0) → value p m = 0 := by
  constructor
  · rintro ⟨w,rfl⟩ A inst p h
    simp [value_inc,h]
  · intro kill
    classical
    let L := LinearMap.range (inc ℤ P)
    let q := L.mkQ
    let p := fun v => q (atom ℤ v)
    have h : ∀ e, cost p (P e) = 0 := by
      intro e
      change q (atom ℤ _) + q (atom ℤ _) + q (atom ℤ _) = 0
      rw [← map_add, ← map_add]
      exact (Submodule.Quotient.mk_eq_zero L).mpr ⟨_,inc_single P e⟩
    have hh := kill p h
    apply (Submodule.Quotient.mk_eq_zero L).mp
    change q m = 0
    rw [expand m,map_sum]
    simp only [map_zsmul]
    exact hh

/-- A scalar dual identity, convenient for checking exact fractional weights. -/
lemma test_unit (P : E → Triple r) (w : E → K) :
    UnitMargins P w ↔ ∀ p : Node r → K, (∑ e, w e * cost p (P e)) = ∑ v, p v := by
  have dot (p : Node r → K) :
      (∑ v, inc K P w v * p v) = ∑ e, w e * cost p (P e) := by
    simp only [inc_apply,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    simp [column,atom,Pi.single_apply,add_mul,mul_add,mul_ite,ite_mul,sum_add_distrib,cost]
  constructor
  · intro h p
    rw [← dot,h]
    simp
  · intro h
    funext v
    have hh := h (Pi.single v 1)
    rw [← dot] at hh
    simpa [Pi.single_apply,mul_ite] using hh

lemma B_total {g : T r} {b : PairB r → K} (h : Extends g b) : ∑ e, b e = 1 := by
  obtain ⟨u,hu⟩ := h
  unfold UnitMargins at hu
  rw [inc_split] at hu
  have h₁ : ∀ e, column K (core g e) (X (B r)) = 0 := by
    rintro (⟨j,i⟩ | ⟨j,i⟩ | ⟨j,i⟩) <;> simp [column,core,atom,B,ox,ex,X,Y,Z]
  have h₂ : ∀ e : PairB r, column K (face e) (X (B r)) = 1 := by
    rintro (y|y) <;> simp [column,face,atom,X,Y,Z]
  simpa [inc_apply,h₁,h₂] using congrFun hu (X (B r))

end Primrose.Pruning
