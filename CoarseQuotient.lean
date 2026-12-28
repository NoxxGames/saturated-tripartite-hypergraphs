module

public import LowerFamilies

@[expose] public section

/-! Appendix D. The actual residual quotient in both examples. Every
physical row can reach the same coarse displacement, and the intact
coarse-zero corrections allow all possible shifts in the small fibre. -/

namespace Primrose.SignedPart.Lift
open Finset Ten Pattern
namespace Pattern
variable {A W : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {s : ℕ} [NeZero s] {P : Pattern A} {κ : Board A s → ZMod s}

def tag (P : Pattern A) (κ : Board A s → ZMod s) (i : Board A s) := κ i - (P.F i.1 : ZMod s)
def input (P : Pattern A) (v : Board A s) := v.2 - (P.C v.1 : ZMod s)
def output (P : Pattern A) (z : Board A s) := z.2 - (P.D z.1 : ZMod s)

/-- A comparison reducing each coarse column to the reference column. -/
structure Connected (P : Pattern A) (κ : Board A s → ZMod s) (height : A → ℕ) : Prop where
  valid : P.Valid
  base : P.C 0 = 0
  fibre : Function.Surjective (P.tag κ)
  step : ∀ x : A, x ≠ 0 → ∃ i j : A, ¬P.forbidden i x ∧
    x+P.b i = j+P.d ∧ height j < height x

variable {height : A → ℕ} (c : Connected P κ height)
  [AddCommGroup W] {f g h : Board A s → W}
  (L : Laws (survives (P.base κ) P.lists (P.deleted κ)) f g h)

include c

theorem exists_arc (i : Board A s) (j : A) (y : ZMod s) :
    survives (P.base κ) P.lists (P.deleted κ) i (j,y) (j+P.d,y+P.tag κ i) := by
  rw [support c.valid]
  refine ⟨(c.valid.supp _ _ _).mpr (Or.inr rfl),?_⟩
  simp [Pattern.fibre,c.valid.alt,tag,sub_eq_add_neg]

include L

theorem arc (i : Board A s) (j : A) (y : ZMod s) :
    f i + g (j,y) = h (j+P.d,y+P.tag κ i) :=
  L _ _ _ (exists_arc c _ _ _)

theorem increment (i : Board A s) (j : A) (y : ZMod s) (t : ZMod s)
    (hi : P.tag κ i = t) {r : Board A s} (hr : P.tag κ r = 0) :
    g (j,y+t) - g (j,y) = f i - f r := by
  have q := arc c L r j (y+t)
  have u := arc c L i j y
  rw [hr,add_zero] at q
  rw [hi,← q] at u
  calc
    _ = f r + g (j,y+t) - f r - g (j,y) := by abel
    _ = _ := by rw [← u]; abel

theorem descend (x : A) (y : ZMod s) :
    g (x,y) = g (0,y-(P.C x : ZMod s)) := by
  have by_rank (n : ℕ) : ∀ x, height x ≤ n →
      ∀ y, g (x,y) = g (0,y-(P.C x : ZMod s)) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx v
      by_cases zero : x=0
      · simp [zero,c.base]
      obtain ⟨i,j,ok,eq,lt⟩ := c.step x zero
      let r := (i,(0:ZMod s))
      have good : survives (P.base κ) P.lists (P.deleted κ) r (x,v) (x+P.b i,v+κ r) := by
        rw [support c.valid]
        refine ⟨(c.valid.supp _ _ _).mpr (Or.inl ⟨rfl,ok⟩),?_⟩
        simp [Pattern.fibre,r,c.valid.eqn i x ok]
      have rel : f r + g (x,v) = h (x+P.b i,v+κ r) := L _ _ _ good
      have step' := arc c L r j (v+(P.F i : ZMod s))
      have align : v+(P.F i : ZMod s)+P.tag κ r = v+κ r := by
        unfold tag
        change v + (P.F i : ZMod s) + (κ r - (P.F i : ZMod s)) = _
        abel
      rw [align,← eq,← rel] at step'
      have ee := c.valid.eqn i x ok
      rw [eq,c.valid.alt] at ee
      rw [← add_left_cancel step',ih (height j) (by omega) j le_rfl,ee,Int.cast_add]
      congr 2
      abel
  exact by_rank _ x le_rfl y

theorem affine :
    ∃ (D : ZMod s →+ W) (p q : W),
      (∀ i, f i = p + D (P.tag κ i)) ∧ (∀ j, g j = q + D (P.input j)) ∧
      (∀ k, h k = p+q+D (P.output k)) := by
  obtain ⟨r,hr⟩ := c.fibre 0
  let U : ZMod s → W := fun t => g (0,t) - g (0,0)
  have eq (t : ZMod s) (i : Board A s) (hi : P.tag κ i = t) :
      f i - f r = U t := by
    have e := increment c L i 0 0 t hi hr
    rw [zero_add] at e
    exact e.symm
  let D : ZMod s →+ W := AddMonoidHom.mk' U (by
    intro x y
    obtain ⟨i,hi⟩ := c.fibre y
    have e := increment c L i 0 x y hi hr
    rw [eq _ _ hi] at e
    calc
      U (x+y) = U x + (g (0,x+y) - g (0,x)) := by unfold U; abel
      _ = _ := by rw [e])
  have hg (j : Board A s) : g j = g (0,0) + D (P.input j) := by
    rcases j with ⟨x,y⟩
    change g (x,y) = g (0,0) + (g (0,y - (P.C x : ZMod s)) - g (0,0))
    rw [add_sub_cancel,descend c L]
  refine ⟨D,f r,g (0,0),?_,hg,?_⟩
  · intro i
    change f i = f r + U (P.tag κ i)
    rw [← eq _ i rfl,add_sub_cancel]
  · rintro ⟨k,t⟩
    have e := arc c L r (k-P.d) t
    rw [hr,add_zero,sub_add_cancel,hg] at e
    have he : P.D k = P.C (k-P.d) := by simpa using c.valid.alt (k-P.d)
    rw [← e, add_assoc, show P.output (k,t) = P.input (k-P.d,t) by simp [output,input,he]]

end Pattern
end Primrose.SignedPart.Lift
