module

public import PruneFibre

@[expose] public section

/-! Sparse natural-number certificates for the small projection examples.
The certificate checker evaluates each actual vertex margin in ℕ. Its
soundness proof normalizes the same coefficients in the real polytope. -/
namespace Primrose.Pruning
open Finset

variable {r : ℕ} {g : T r}

abbrev Certificate (r : ℕ) := List (Edge r × ℕ)

def weight : Certificate r → Edge r → ℕ
  | [],_ => 0
  | (e,a)::l,i => (if i = e then a else 0) + weight l i

def touches (d : Triple r) : Node r → Bool
  | .inl x => decide (x = d.1)
  | .inr (.inl y) => decide (y = d.2.1)
  | .inr (.inr z) => decide (z = d.2.2)

def checkSum (g : T r) : Certificate r → Node r → ℕ
  | [],_ => 0
  | (e,a)::l,v => (if touches (edge g e) v then a else 0) + checkSum g l v

lemma touches_iff (d : Triple r) (v : Node r) :
    column ℝ d v = if touches d v then 1 else 0 := by
  rcases v with x|(y|z) <;> simp [column,atom,X,Y,Z,touches,Pi.single_apply]

lemma check_sound (g : T r) (l : Certificate r) (v : Node r) :
    inc ℝ (edge g) (fun i => (weight l i : ℝ)) v = checkSum g l v := by
  induction l with
  | nil =>
    change inc ℝ (edge g) (fun _ => ((0:ℕ):ℝ)) v = ((0:ℕ):ℝ)
    simp only [Nat.cast_zero,inc_apply,zero_mul,sum_const_zero]
  | cons e l ih =>
    obtain ⟨e,a⟩ := e
    have he : (fun i => (weight ((e,a)::l) i : ℝ)) =
        (a:ℝ) • (Pi.single e 1 : Edge r → ℝ) + (fun i => (weight l i:ℝ)) := by
      funext i
      by_cases h : i=e <;> simp [weight,h]
    rw [he,map_add,map_smul,inc_single,Pi.add_apply,Pi.smul_apply,ih,smul_eq_mul,touches_iff,checkSum]
    split <;> simp

noncomputable def normalize (l : Certificate r) (d : ℕ) (i : Edge r) : ℝ :=
  (d:ℝ)⁻¹ * weight l i

lemma certified {l : Certificate r} {d : ℕ} (hd : 0 < d) (h : ∀ v, checkSum g l v = d) :
    normalize l d ∈ polytope g := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  constructor
  · change inc ℝ (edge g) ((d:ℝ)⁻¹ • (fun i => (weight l i:ℝ))) = 1
    rw [map_smul]
    funext v
    rw [Pi.smul_apply,check_sound,h,smul_eq_mul,inv_mul_cancel₀ hp.ne']
    rfl
  · intro e
    unfold normalize
    positivity

lemma certificate_vertex (g : T r) (e : PairB r) (d : ℕ) (l : Certificate r)
    (hd : 0 < d) (h : ∀ v, checkSum g l v = d)
    (hB : ∀ b : PairB r, weight l (.inr b) = if b=e then d else 0) :
    Pi.single e 1 ∈ projection g := by
  refine ⟨normalize l d,certified hd h,?_⟩
  funext b
  change (d:ℝ)⁻¹ * weight l (.inr b) = _
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [hB,Pi.single_apply]
  split <;> simp [hp.ne']

def simplex (r : ℕ) : Set (PairB r → ℝ) :=
  {b | totalB r ℝ b = 1 ∧ ∀ e, 0 ≤ b e}

lemma projection_subset (g : T r) : projection g ⊆ simplex r := by
  rintro _ ⟨w,⟨hw,hp⟩,rfl⟩
  exact ⟨project_total hw,fun e => hp (.inr e)⟩

lemma all_simplex (g : T r) (h : ∀ e : PairB r, Pi.single e 1 ∈ projection g) :
    projection g = simplex r := by
  refine Set.Subset.antisymm (projection_subset _) ?_
  rintro b ⟨ht,hp⟩
  choose w hw he using h
  change (∑ e, b e) = 1 at ht
  refine ⟨∑ e, b e • w e,⟨?_,?_⟩,?_⟩
  · have hm (e) : inc ℝ (edge g) (w e) = 1 := (hw e).1
    rw [UnitMargins,map_sum]
    simp only [map_smul,hm,← sum_smul,ht,one_smul]
  · intro a
    rw [Finset.sum_apply]
    exact sum_nonneg fun e _ => mul_nonneg (hp e) ((hw e).2 a)
  · rw [map_sum]
    simp only [map_smul,he,← Pi.single_smul,smul_eq_mul,mul_one]
    funext e
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single e b

lemma dual_bound (g : T r) (e : PairB r) (p : Node r → ℤ)
    (hs : ∑ v, p v = 2)
    (hc : ∀ i, (if i = (.inr e : Edge r) then 3 else 0) ≤ cost p (edge g i))
    {b : PairB r → ℝ} (hb : b ∈ projection g) : b e ≤ 2/3 := by
  obtain ⟨w,⟨hw,hp⟩,rfl⟩ := hb
  let f := fun v => (p v : ℝ)
  have ht := (test_unit _ _).mp hw f
  have he : ∑ v, f v = 2 := by unfold f; rw [← Int.cast_sum,hs]; norm_num
  have hl : (∑ i, w i * (if i = (.inr e : Edge r) then 3 else 0)) ≤ ∑ i, w i * cost f (edge g i) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hp i)
    have h := hc i
    unfold cost f
    unfold cost at h
    split at h <;> rename_i hh <;> simp only [hh,↓reduceIte] at * <;> exact_mod_cast h
  rw [ht,he] at hl
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] at hl
  change w (.inr e) ≤ 2/3
  linarith

end Primrose.Pruning
