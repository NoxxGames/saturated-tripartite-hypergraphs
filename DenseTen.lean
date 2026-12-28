module

public import PhysicalTen

@[expose] public section

/-!
# Integer charge sufficiency, first step

This is the dense affine-addition argument specialized to zero extra edge
damage. Deleted sets are A (row labels), B (columns), and C (symbols).
We compare two column increments with the same two surviving physical rows.
The exclusion cost is at most 2(r+1)+2r, so the proof also works at 4r+3.
-/
namespace Primrose.Ten
open Finset

variable {V W I : Type} [Fintype V] [DecidableEq V]

/-- Four translated sets cannot block all choices when their total size is
smaller than the ambient cardinality. -/
theorem avoid_four (A B C D : Finset V) (a b c d : V ≃ V)
    (h : A.card + B.card + C.card + D.card < Fintype.card V) :
    ∃ x : V, a x ∉ A ∧ b x ∉ B ∧ c x ∉ C ∧ d x ∉ D := by
  let W₁ := A.image a.symm
  let W₂ := B.image b.symm
  let W₃ := C.image c.symm
  let W₄ := D.image d.symm
  have hu : ((W₁ ∪ W₂) ∪ (W₃ ∪ W₄)).card < (univ : Finset V).card := by
    rw [card_univ]
    have h₁ : W₁.card ≤ A.card := card_image_le
    have h₂ : W₂.card ≤ B.card := card_image_le
    have h₃ : W₃.card ≤ C.card := card_image_le
    have h₄ : W₄.card ≤ D.card := card_image_le
    have h₅ := card_union_le W₁ W₂
    have h₆ := card_union_le W₃ W₄
    have h₇ := card_union_le (W₁ ∪ W₂) (W₃ ∪ W₄)
    omega
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hu
  simp only [mem_union, not_or] at hx
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · exact fun ha => hx.1.1 (mem_image.mpr ⟨a x, ha, a.symm_apply_apply x⟩)
  · exact fun hb => hx.1.2 (mem_image.mpr ⟨b x, hb, b.symm_apply_apply x⟩)
  · exact fun hc => hx.2.1 (mem_image.mpr ⟨c x, hc, c.symm_apply_apply x⟩)
  · exact fun hd => hx.2.2 (mem_image.mpr ⟨d x, hd, d.symm_apply_apply x⟩)

variable [AddCommGroup V] [AddCommGroup W]
variable {A B C : Finset V} {r : ℕ}

/-- Bounds for the three missing sets. We may discard one extra row *label*
when picking a representative. Its physical row is not removed. -/
structure Dense (A B C : Finset V) (r : ℕ) : Prop where
  rows : A.card ≤ r + 1
  cols : B.card ≤ r
  syms : C.card ≤ r
  room : 4*r + 3 ≤ Fintype.card V

namespace Dense

variable (h : Dense A B C r)
include h

theorem walk (t u : V) : ∃ b : V, b ∉ B ∧ b + t ∉ B ∧ b + t + u ∉ B := by
  have hb := h.cols
  have hm := h.room
  obtain ⟨b,hb₀,hb₁,hb₂,_⟩ := avoid_four B B B ∅ (Equiv.refl V) (Equiv.addRight t)
    ((Equiv.addRight t).trans (Equiv.addRight u)) (Equiv.refl V) (by rw [card_empty]; omega)
  exact ⟨b,hb₀,hb₁,hb₂⟩

theorem contact (t : V) : ∃ b : V, b ∉ B ∧ t + b ∉ C := by
  have hb := h.cols
  have hc := h.syms
  have hm := h.room
  obtain ⟨b,hb₀,hc₀,_⟩ := avoid_four B C ∅ ∅ (Equiv.refl V) (Equiv.addLeft t)
    (Equiv.refl V) (Equiv.refl V) (by rw [card_empty]; omega)
  exact ⟨b,hb₀,hc₀⟩

variable {a : I → V} {T : Finset I} {f : I → W} {g l : V → W}
variable (rep : ∀ x ∉ A, ∃ i ∉ T, a i = x)
variable (eqn : ∀ i ∉ T, ∀ b ∉ B, a i + b ∉ C → f i + g b = l (a i + b))
include rep eqn

/-- Every surviving column pair with displacement t has the same increment. -/
theorem compare (t u v : V) (hu : u ∉ B) (hu' : u+t ∉ B)
    (hv : v ∉ B) (hv' : v+t ∉ B) :
    g (u+t) - g u = g (v+t) - g v := by
  have ha := h.rows
  have hc := h.syms
  have hm := h.room
  obtain ⟨x,hx,hxt,h₁,h₂⟩ := avoid_four A A C C (Equiv.refl V) (Equiv.addRight t)
    ((Equiv.addRight t).trans (Equiv.addRight u))
    ((Equiv.addRight t).trans (Equiv.addRight v)) (by omega)
  obtain ⟨i,hi,hix⟩ := rep x hx
  obtain ⟨j,hj,hjx⟩ := rep (x+t) hxt
  have step (s : V) (hs : s ∉ B) (hst : s+t ∉ B) (hgood : x+t+s ∉ C) :
      g (s+t) - g s = f j - f i := by
    have hz : a i + (s+t) = a j + s := by rw [hix,hjx]; abel
    have hzj : a j + s ∉ C := by rwa [hjx]
    have hzi : a i + (s+t) ∉ C := by rwa [hz]
    have h₃ := eqn i hi (s+t) hst hzi
    rw [hz, ← eqn j hj s hs hzj] at h₃
    calc
      _ = (f i + g (s+t)) - f i - g s := by abel
      _ = _ := by rw [h₃]; abel
  exact (step u hu hu' h₁).trans (step v hv hv' h₂).symm

theorem increments :
    ∃ D : V →+ W, ∀ b t : V, b ∉ B → b+t ∉ B → g (b+t) - g b = D t := by
  have pair (t : V) : ∃ b : V, b ∉ B ∧ b+t ∉ B := by
    obtain ⟨b,hb,hbt,_⟩ := h.walk t 0
    exact ⟨b,hb,hbt⟩
  choose base hb hbt using pair
  let δ : V → W := fun t => g (base t+t) - g (base t)
  have same (b t : V) (x : b ∉ B) (y : b+t ∉ B) : g (b+t) - g b = δ t :=
    h.compare rep eqn t b (base t) x y (hb t) (hbt t)
  have additive (t u : V) : δ (t+u) = δ t + δ u := by
    obtain ⟨b,hb₀,hb₁,hb₂⟩ := h.walk t u
    rw [← same b t hb₀ hb₁, ← same (b+t) u hb₁ hb₂,
        ← same b (t+u) hb₀ (by rwa [← add_assoc]), ← add_assoc]
    abel
  exact ⟨AddMonoidHom.mk' δ additive, same⟩

/-- The column and symbol potentials must both be affine with one common slope. -/
theorem affine :
    ∃ (D : V →+ W) (q w : W),
      (∀ b ∉ B, g b = q + D b) ∧ (∀ c ∉ C, l c = w + D c) := by
  obtain ⟨D,H⟩ := h.increments rep eqn
  obtain ⟨b,hb,_,_⟩ := h.walk 0 0
  have hg (u : V) (hu : u ∉ B) : g u = (g b - D b) + D u := by
    have ht : b + (u-b) = u := by abel
    have he := H b (u-b) hb (by rwa [ht])
    rw [ht, map_sub] at he
    calc
      _ = (g u - g b) + g b := by abel
      _ = _ := by rw [he]; abel
  obtain ⟨u,_,hu⟩ := h.contact 0
  have hc₀ : u ∉ C := by simpa using hu
  refine ⟨D,g b - D b,l u - D u,hg,?_⟩
  intro v hv
  have ha := h.rows
  have hcols := h.cols
  have hm := h.room
  obtain ⟨x,hx,h₁,h₂,_⟩ := avoid_four A B B ∅ (Equiv.refl V)
    (Equiv.subLeft u) (Equiv.subLeft v) (Equiv.refl V) (by rw [card_empty]; omega)
  obtain ⟨i,hi,hix⟩ := rep x hx
  have hl (s : V) (hs : s ∉ C) (hs' : s-x ∉ B) :
      l s = f i + ((g b - D b) + D (s-x)) := by
    have he : a i + (s-x) = s := by rw [hix]; abel
    have hp := eqn i hi (s-x) hs' (by rwa [he])
    rw [he, hg (s-x) hs'] at hp
    exact hp.symm
  rw [hl u hc₀ h₁, hl v hv h₂, map_sub, map_sub]
  abel

end Dense
end Primrose.Ten
