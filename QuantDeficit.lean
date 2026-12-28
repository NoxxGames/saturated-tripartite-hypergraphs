module

public import QuantLift

@[expose] public section

/-! Identification with the formula in the paper. The constant potential
1/3 pays one on each live edge. Its operator error is the vertex deficit. -/
namespace Primrose.Sharp.Quant
open Finset Balance Slack

variable {I V : Type} {H : I → V → V → Prop} {X : Finset I} {Y Z : Finset V}
  {n η : ℕ} {l v p : vec I V}

def active (X : Finset I) (Y Z : Finset V) : Nodes I V → Prop
  | .inl i => i ∈ X
  | .inr (.inl j) => j ∈ Y
  | .inr (.inr k) => k ∈ Z

def third : vec I V := fun _ => 1/3

theorem count_live (H : I → V → V → Prop) (x : Nodes I V) (hx : active X Y Z x) :
    margin X Y Z (pay H third) x = (degree X Y Z H x : ℚ) := by
  classical
  have agree (i) (hi : i ∈ X) (j) (hj : j ∈ Y) (k) (hk : k ∈ Z) :
      pay H third i j k = distribute X Y Z H 1 i j k := by
    by_cases h : H i j k <;> norm_num [pay, third, distribute, onBox, hi, hj, hk, h]
  rw [← mul_one (degree X Y Z H x : ℚ), ← demand]
  rcases x with i | j | k
  · exact sum_congr rfl fun j hj => sum_congr rfl fun k hk => agree i hx j hj k hk
  · exact sum_congr rfl fun i hi => sum_congr rfl fun k hk => agree i hi j hx k hk
  · exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => agree i hi j hj k hx

private theorem third_sum {A : Type} {s : Finset A} (hs : s.card = n)
    (f : A → Nodes I V) : (∑ x ∈ s, third (f x)) = (n:ℚ)/3 := by
  simp only [third, sum_const, hs, nsmul_eq_mul]
  ring

variable [DecidableEq I] [DecidableEq V]

noncomputable def deficit (H : I → V → V → Prop) (X : Finset I) (Y Z : Finset V)
    (n : ℕ) : vec I V := fun x => (n:ℚ)/3 - op H X Y Z n third x

theorem deficit_active (H : I → V → V → Prop) (hx : X.card = n) (hy : Y.card = n)
    (hz : Z.card = n) {x : Nodes I V} (h : active X Y Z x) :
    deficit H X Y Z n x = (n:ℚ) - degree X Y Z H x := by
  rw [← count_live H _ h]
  change (n:ℚ)/3 - applyOp H X Y Z n third x = _
  rcases x with i | j | k
  · change i ∈ X at h
    rw [applyOp, ite_eq_left h, third_sum hy col, third_sum hz symb, row]
    ring
  · change j ∈ Y at h
    rw [applyOp, ite_eq_left h, third_sum hx row, third_sum hz symb, col]
    ring
  · change k ∈ Z at h
    rw [applyOp, ite_eq_left h, third_sum hx row, third_sum hy col, symb]
    ring

theorem deficit_inactive (H : I → V → V → Prop) (n : ℕ) {x : Nodes I V}
    (h : ¬active X Y Z x) : deficit H X Y Z n x = 0 := by
  change (n:ℚ)/3 - applyOp H X Y Z n third x = 0
  rcases x with i | j | k <;> simp only [active] at h <;>
    rw [applyOp, ite_eq_right h] <;> unfold third <;> ring

theorem deficit_bounds (hx : X.card = n) (hy : Y.card = n) (hz : Z.card = n)
    (err : ErrorBound H X Y Z n η) (x : Nodes I V) :
    0 ≤ deficit H X Y Z n x ∧ deficit H X Y Z n x ≤ η := by
  by_cases h : active X Y Z x
  case neg => rw [deficit_inactive H n h]; exact ⟨le_rfl, Nat.cast_nonneg _⟩
  have e := err third (1/3) 0 (by norm_num) le_rfl (by intro; norm_num [third, Box]) x
  have low : -(1/3:ℚ) ≤ deficit H X Y Z n x := by
    unfold deficit
    unfold Interval at e
    unfold third at e ⊢
    linarith only [e.1]
  refine ⟨?_, ?_⟩
  · rw [deficit_active H hx hy hz h] at low ⊢
    by_cases le : degree X Y Z H x ≤ n
    · exact sub_nonneg.mpr (Nat.cast_le.mpr le)
    have gt : (n:ℚ)+1 ≤ degree X Y Z H x :=
      by exact_mod_cast (show n+1 ≤ degree X Y Z H x by omega)
    linarith only [gt,low]
  · unfold deficit
    unfold Interval at e
    unfold third at e ⊢
    linarith only [e.2]

theorem deficit_balanced (H : I → V → V → Prop)
    (hx : X.card = n) (hy : Y.card = n) (hz : Z.card = n) :
    Balanced X Y Z (deficit H X Y Z n) := by
  have part {A : Type} (s : Finset A) (hs : s.card = n) (f : A → Nodes I V)
      (ha : ∀ i ∈ s, active X Y Z (f i)) :
      (∑ i ∈ s, deficit H X Y Z n (f i)) =
        (n:ℚ)*n - ∑ i ∈ s, margin X Y Z (pay H third) (f i) := by
    have eq (i) (hi : i ∈ s) : deficit H X Y Z n (f i) =
        (n:ℚ) - margin X Y Z (pay H third) (f i) := by
      rw [deficit_active H hx hy hz (ha i hi), count_live H _ (ha i hi)]
    rw [sum_congr rfl eq, sum_sub_distrib, sum_const, hs, nsmul_eq_mul]
  have b := balanced_margin X Y Z (pay H third)
  unfold Balanced
  rw [part X hx row (fun _ hi => hi), part Y hy col (fun _ hj => hj),
    part Z hz symb (fun _ hk => hk)]
  exact ⟨congrArg _ b.1, congrArg _ b.2⟩

/-- For the very same normalized solution p, the potential q = n p - 1/3
lifts the deficit. This identifies its edge weights with the printed formula. -/
theorem Response.deficit_eq (h : Response H X Y Z n p (fun _ => 1))
    (hy : Y.card = n) (hz : Z.card = n) :
    Response H X Y Z n ((n:ℚ) • p - third) (deficit H X Y Z n) := by
  intro x
  have s : mass Y Z (third : vec I V) = 2*(n:ℚ)/3 := by
    rw [mass, third_sum hy col, third_sum hz symb]
    ring
  rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    mass_sub, mass_smul, s, deficit]
  linarith only [congrArg (fun r : ℚ => (n:ℚ)*r) (h x)]

variable [Fintype I] [Fintype V] [Nonempty V]

theorem Response.deficit_lift (h : Response H X Y Z n p (fun _ => 1))
    (err : ErrorBound H X Y Z n η)
    (hx : X.card = n) (hy : Y.card = n) (hz : Z.card = n) (hn : 8*η < n) :
    ∃ q, Balanced X Y Z q ∧ Margins X Y Z (pay H q) (deficit H X Y Z n) ∧
      (∀ x, |q x| ≤ (η:ℚ)/gap n η) ∧
      ∀ i j k, H i j k → pay H p i j k = (1 + pay H q i j k)/n := by
  have hq := h.deficit_eq hy hz
  obtain ⟨bal, marg⟩ := hq.gram (deficit_balanced H hx hy hz) hy hz (by omega)
  have bound := hq.bound err hy hz hn (Nat.cast_nonneg η)
    (fun x => by rw [neg_zero]; exact deficit_bounds hx hy hz err x)
  rw [mul_zero, add_zero, mul_div_mul_left _ _ (by norm_num : (3:ℚ) ≠ 0)] at bound
  refine ⟨_, bal, marg, bound, ?_⟩
  intro i j k he
  rw [eq_div_iff (cast_pos hn).ne']
  simp only [pay, ite_eq_left he, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, third]
  ring

end Primrose.Sharp.Quant
