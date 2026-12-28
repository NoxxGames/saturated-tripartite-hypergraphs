module

public import General
public import Positive

@[expose] public section

namespace Primrose.CloneWeight
open Finset Host
variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {p r n : ℕ} {f g : I → G} {X Y : Finset I}

omit [Fintype G] in
theorem weak_copies (hf : copies f p) : copies f (p+1) :=
  ⟨hf.1,let ⟨s,hs,h⟩ := hf.2; ⟨s,by omega,h⟩⟩

omit [Fintype G] in
lemma trans (hf : copies f p) (e : G ≃ G) : copies (fun i => e (f i)) p := by
  constructor
  · intro x
    simpa only [← e.eq_symm_apply] using hf.1 (e.symm x)
  obtain ⟨s,hs,h⟩ := hf.2
  exact ⟨s,hs,fun a ha b hb eq => h ha hb (e.injective eq)⟩

omit [Fintype G] in
lemma small (hf : copies f p) (X : Finset I) (a : G) :
    (X.filter (fun i => f i = a)).card ≤ 2 := by
  apply le_trans _ (hf.1 a)
  exact card_le_card (fun x h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)

/-- Only a missing or repeated label contributes error. -/
theorem badLabels (hf : copies f (p+1)) (hX : X.card = n)
    (size : Fintype.card G + p = n+r) :
    ∃ B : Finset G, B.card ≤ r+p+2 ∧
      ∀ z ∉ B, (X.filter fun i => f i=z).card = 1 := by
  obtain ⟨E,he,his⟩ := hf.2
  let A := X \ E
  have hi : Set.InjOn f ↑A :=
    his.mono (fun i h => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩)
  let B := (univ \ A.image f) ∪ E.image f
  refine ⟨B,?_,?_⟩
  · have ht := card_union_le (univ \ A.image f) (E.image f)
    rw [card_univ_sdiff,card_image_of_injOn hi] at ht
    have h1 := card_sdiff_add_card_inter X E
    have h2 := card_le_card (inter_subset_right (s₁:=X) (s₂:=E))
    have h3 : (E.image f).card ≤ E.card := card_image_le
    unfold B A at *
    omega
  intro z hz
  have keep : z ∈ A.image f := by
    by_contra h
    exact hz (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,h⟩))
  obtain ⟨i,hi',rfl⟩ := mem_image.mp keep
  apply card_eq_one.mpr
  refine ⟨i,?_⟩
  ext j
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨hj,eq⟩
    have n : j ∉ E := fun h => hz (mem_union_right _ (mem_image.mpr ⟨j,h,eq⟩))
    exact hi (mem_sdiff.mpr ⟨hj,n⟩) hi' eq
  · rintro rfl
    exact ⟨(mem_sdiff.mp hi').1,rfl⟩

omit [Fintype G] in
lemma preimage_le (hf : copies f p) (X : Finset I) (B : Finset G) :
    (X.filter fun i => f i ∈ B).card ≤ 2 * B.card := by
  have hu : ∀ i, (if f i ∈ B then 1 else 0 : ℕ) = ∑ j ∈ B, if f i=j then 1 else 0 :=
    fun _ => (sum_ite_eq B _ (fun _ => (1:ℕ))).symm
  rw [card_filter]
  simp_rw [hu]
  rw [sum_comm,Nat.mul_comm]
  apply le_trans (b:=∑ _ ∈ B,(2:ℕ))
  · apply sum_le_sum
    intro a _
    rw [← card_filter]
    exact small hf _ _
  simp

def eta (r p : ℕ) : ℕ := 2*(r+p+2)

theorem weighted_discrepancy (hf : copies f (p+1)) (hg : copies g (p+1)) (hY : Y.card=n)
    (size : Fintype.card G+p=n+r) (X : Finset I)
    (v : I → ℚ) {B : ℚ} (hb : 0 ≤ B) (bound : ∀ i, |v i| ≤ B) :
    |(∑ i ∈ X,v i) - ∑ i ∈ X,∑ j ∈ Y, if f i=g j then v i else 0| ≤ (eta r p:ℚ)*B := by
  obtain ⟨D,hd,ok⟩ := badLabels hg hY size
  let bad := X.filter fun i => f i ∈ D
  have hn : bad.card ≤ eta r p := (preimage_le hf X D).trans (Nat.mul_le_mul_left _ hd)
  let err (i : I) := v i - ∑ j ∈ Y,if f i=g j then v i else 0
  have formula : ∀ i, err i = (1 - ((Y.filter fun j => g j=f i).card:ℚ))*v i := by
    intro i
    unfold err
    simp_rw [eq_comm (a:=f i)]
    rw [← sum_filter,sum_const,nsmul_eq_mul,sub_mul,one_mul]
  rw [← sum_sub_distrib]
  have reduce : (∑ i ∈ bad,err i) = ∑ i ∈ X,err i := by
    apply sum_subset (filter_subset _ _)
    intro i hi n
    have out : f i ∉ D := fun h => n (mem_filter.mpr ⟨hi,h⟩)
    rw [formula, ok (f i) out]
    simp
  change |∑ i ∈ X,err i| ≤ _
  rw [← reduce]
  apply le_trans (abs_sum_le_sum_abs err bad)
  calc
    _ ≤ ∑ _ ∈ bad,B := by
      apply sum_le_sum
      intro i _
      rw [formula,abs_mul]
      have lo : 0 ≤ ((Y.filter fun j => g j=f i).card:ℚ) := by positivity
      have hi : ((Y.filter fun j => g j=f i).card:ℚ) ≤ 2 := by exact_mod_cast small hg Y (f i)
      have z : |1 - ((Y.filter fun j => g j=f i).card:ℚ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith,by linarith⟩
      exact (mul_le_mul_of_nonneg_right z (abs_nonneg _)).trans (by simpa using bound i)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hb

theorem pair_estimate
    (hf : copies f (p+1)) (hg : copies g (p+1)) (hX : X.card=n) (hY : Y.card=n)
    (size : Fintype.card G+p=n+r)
    (t : ℚ) (v w : I → ℚ) {B : ℚ} (hb : 0 ≤ B) (bt : |t|≤B)
    (bv : ∀ i, |v i| ≤ B) (bw : ∀ j, |w j| ≤ B) :
    |(n:ℚ)*t + (∑ i ∈ X, v i) + (∑ j ∈ Y, w j) -
      ∑ i ∈ X,∑ j ∈ Y, if f i=g j then t+v i+w j else 0| ≤
        3*(eta r p:ℚ)*B := by
  have h₁ := weighted_discrepancy hf hg hY size X (fun _ => t) hb (fun _ => bt)
  have h₂ := weighted_discrepancy hf hg hY size X v hb bv
  have h₃ := weighted_discrepancy hg hf hX size Y w hb bw
  rw [sum_const,hX,nsmul_eq_mul] at h₁
  have eq : (∑ i ∈ X,∑ j ∈ Y, if f i=g j then t+v i+w j else 0) =
      (∑ i ∈ X,∑ j ∈ Y, if f i=g j then t else 0) +
      (∑ i ∈ X,∑ j ∈ Y, if f i=g j then v i else 0) +
      (∑ j ∈ Y,∑ i ∈ X, if g j=f i then w j else 0) := by
    rw [sum_comm (s:=Y), ← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl (fun j _ => ?_)
    by_cases e : f i = g j <;> simp [e,eq_comm]
  rw [eq]
  rcases abs_le.mp h₁ with ⟨a,b⟩
  rcases abs_le.mp h₂ with ⟨d,e⟩
  rcases abs_le.mp h₃ with ⟨u,h⟩
  apply abs_le.mpr
  constructor <;> linarith only [a,b,d,e,u,h]

end Primrose.CloneWeight
