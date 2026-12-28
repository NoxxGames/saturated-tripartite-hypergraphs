module

public import Maximum

@[expose] public section

namespace Primrose.Slack
open Finset
variable {A B : Type}

lemma entries (K : Finset A) (v : A → ℚ) {t c p q : ℚ}
    (h : ∀ i ∈ K, Box t c p q (v i)) :
    -(K.card:ℚ)*q*c ≤ ∑ i ∈ K, v i ∧ (∑ i ∈ K, v i) ≤ K.card*(p*t + q*c) := by
  have lo : (∑ _i ∈ K, -q*c) ≤ ∑ i ∈ K, v i := sum_le_sum fun i hi => (h i hi).1
  have hi : (∑ i ∈ K, v i) ≤ ∑ _i ∈ K, (p*t + q*c) := sum_le_sum fun i h' => (h i h').2
  simp only [sum_const,nsmul_eq_mul] at lo hi
  exact ⟨by linarith only [lo],hi⟩

/-- A per-vertex error decomposes into missing inputs M, missing outputs C
and a possible exceptional input D. Exactly C = M+D. -/
def Cost (t c p q w j k v : ℚ) (M D : ℕ) (z : ℚ) : Prop :=
  let W := (M:ℚ)*(j+k)+((M:ℚ)+D)*v+D
  let U := (M:ℚ)*(p+q)+((M:ℚ)+D)*w
  (-(D:ℚ)*t-W*c ≤ z ∧ z ≤ U*t+W*c)

variable [DecidableEq A] [DecidableEq B] [Fintype B]

theorem axis (X E : Finset A) (Z : Finset B) (f : A → B) (bad : A → B → Prop)
    [DecidableRel' : ∀ i j, Decidable (bad i j)]
    {n r u : ℕ} (hx : X.card = n) (hz : Z.card = n) (hm : Fintype.card B = n+r)
    (hf : ∀ i ∉ E, ∀ j ∉ E, f i = f j → i = j)
    (hu : (X.filter (fun i => bad i (f i))).card ≤ u)
    (a : ℚ) (b : A → ℚ) (d : B → ℚ) {t c p q w j k v : ℚ}
    (ha : Box t c p j a) (hb : ∀ i, Box t c q k (b i))
    (hd : ∀ i, Box t c w v (d i))
    (he : ∀ i ∈ E, i ∈ X → f i ∈ Z → ¬ bad i (f i) → Box t c 1 1 (d (f i))) :
    ∃ M D : ℕ, M + D ≤ r+u+E.card ∧ (r = 0 → M ≤ r+u) ∧
      D ≤ E.card ∧
      (D ≠ 0 ↔ ∃ i ∈ E, i ∈ X ∧ f i ∈ Z ∧ ¬bad i (f i)) ∧
      Cost t c p q w j k v M D ((n:ℚ)*a + (∑ i ∈ X,b i) + (∑ l ∈ Z,d l) -
        ∑ i ∈ X, ∑ l ∈ Z, if l=f i ∧ ¬bad i l then a+b i+d l else 0) := by
  let S := X.filter fun i => f i ∈ Z ∧ ¬ bad i (f i)
  let G := S \ E
  let M := X \ S
  let C := Z \ G.image f
  let D := S \ G
  have hS : S ⊆ X := filter_subset _ _
  have hG : G ⊆ S := sdiff_subset
  have good : ∀ i ∈ S, f i ∈ Z ∧ ¬bad i (f i) := fun _ hs => (mem_filter.mp hs).2
  have hIm : G.image f ⊆ Z := image_subset_iff.mpr (fun _ hi => (good _ (hG hi)).1)
  have hinj : Set.InjOn f ↑G :=
    fun i hi l hl hh => hf i (mem_sdiff.mp hi).2 l (mem_sdiff.mp hl).2 hh
  have hD : D ⊆ E := by
    intro i hi
    obtain ⟨hs,hg⟩ := mem_sdiff.mp hi
    exact of_not_not (fun h => hg (mem_sdiff.mpr ⟨hs,h⟩))
  have hC : M.card + D.card = C.card := by
    have h1 : M.card + S.card = n := (card_sdiff_add_card_eq_card hS).trans hx
    have h2 : D.card + G.card = S.card := card_sdiff_add_card_eq_card hG
    have h3 : C.card + (G.image f).card = n := (card_sdiff_add_card_eq_card hIm).trans hz
    rw [card_image_of_injOn hinj] at h3
    omega
  let K := X.filter (fun i => bad i (f i))
  have count : M.card + D.card ≤ r+u+E.card := by
    let J := (X \ E) \ K
    have inj : Set.InjOn f ↑J :=
      fun i hi l hl hh => hf _ (mem_sdiff.mp (mem_sdiff.mp hi).1).2
        _ (mem_sdiff.mp (mem_sdiff.mp hl).1).2 hh
    have dj : Disjoint (J.image f) C := by
      refine disjoint_left.mpr ?_
      intro x hxi hc
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hxi
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
      obtain ⟨h₃,h₄⟩ := mem_sdiff.mp h₁
      obtain ⟨hz',hg⟩ := mem_sdiff.mp hc
      exact hg (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨h₃,hz',fun ht => h₂ (mem_filter.mpr ⟨h₃,ht⟩)⟩,h₄⟩,rfl⟩)
    have hj := card_le_univ (J.image f ∪ C)
    rw [card_union_of_disjoint dj,card_image_of_injOn inj,hm] at hj
    have l : X ⊆ J ∪ (E ∪ K) := by
      intro i hi
      by_cases e : i ∈ E
      · exact mem_union_right _ (mem_union_left _ e)
      by_cases t : i ∈ K
      · exact mem_union_right _ (mem_union_right _ t)
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,e⟩,t⟩)
    have l1 := (card_le_card l).trans (card_union_le ..)
    have l2 := card_union_le E K
    change K.card ≤ u at hu
    omega
  refine ⟨M.card,D.card,count,?_,card_le_card hD,?_,?_⟩
  · intro h
    have full : Z = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ];omega)
    have sub : M ⊆ K := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
      refine mem_filter.mpr ⟨h1,?_⟩
      by_contra hk
      exact h2 (mem_filter.mpr ⟨h1,by rw [full];simp,hk⟩)
    exact le_trans (card_le_card sub) (le_trans hu (Nat.le_add_left _ _))
  · rw [← Nat.pos_iff_ne_zero,card_pos]
    constructor
    · rintro ⟨i,hi⟩
      have hs := (mem_sdiff.mp hi).1
      exact ⟨i,hD hi,hS hs,good _ hs⟩
    · rintro ⟨i,hi,hi',hz',hb'⟩
      exact ⟨i,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi',hz',hb'⟩,fun hg => (mem_sdiff.mp hg).2 hi⟩⟩
  have decomp : ((n:ℚ)*a + (∑ i ∈ X,b i) + (∑ l ∈ Z,d l) -
        ∑ i ∈ X, ∑ l ∈ Z, if l=f i ∧ ¬bad i l then a+b i+d l else 0) =
      (∑ _ ∈ M,a) + (∑ i ∈ M,b i) + (∑ l ∈ C,d l) - ∑ i ∈ D,d (f i) := by
    have total :
        (∑ i ∈ X, ∑ l ∈ Z, if l=f i ∧ ¬bad i l then a+b i+d l else 0) =
        (∑ _ ∈ S,a) + (∑ i ∈ S,b i) + ∑ i ∈ S,d (f i) := by
      rw [← sum_add_distrib,← sum_add_distrib]
      unfold S
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      simp only [ite_and]
      rw [sum_ite_eq']
    have e1 : (n:ℚ)*a = (∑ _ ∈ M,a)+(∑ _ ∈ S,a) := by rw [sum_sdiff hS,sum_const,hx,nsmul_eq_mul]
    have e2 : (∑ i ∈ X,b i) = (∑ i ∈ M,b i)+(∑ i ∈ S,b i) := (sum_sdiff hS).symm
    have e3 : (∑ l ∈ Z,d l) = (∑ l ∈ C,d l)+(∑ i ∈ G,d (f i)) := by
      rw [← sum_image hinj,sum_sdiff hIm]
    have e4 : (∑ i ∈ S,d (f i)) = (∑ i ∈ D,d (f i))+(∑ i ∈ G,d (f i)) := (sum_sdiff hG).symm
    rw [total,e1,e2,e3,e4];abel
  rw [decomp]
  have lo := entries M (fun _ => a) (fun _ _ => ha)
  have l1 := entries M b (fun i _ => hb i)
  have l2 := entries C d (fun i _ => hd i)
  have l3 := entries D (fun i => d (f i)) (fun i h =>
    he i (hD h) (hS (mem_sdiff.mp h).1) (good _ (mem_sdiff.mp h).1).1 (good _ (mem_sdiff.mp h).1).2)
  rw [← hC,Nat.cast_add] at l2
  unfold Cost
  constructor <;> linarith only [lo.1,lo.2,l1.1,l1.2,l2.1,l2.2,l3.1,l3.2]
end Primrose.Slack
