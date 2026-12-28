module

public import PruneCertificates

@[expose] public section

/-! Both sharp exceptional bounds, with primal and dual certificates.
The symbol list here starts at 2,0 since the window indexing is C+r. -/
namespace Primrose.Pruning

def p₁ : Node 1 → ℤ
  | .inl (.inl none) => -2
  | .inl (.inl (some x)) => if x = 0 then -1 else if x = 1 then -2 else 0
  | .inl (.inr _) => -1
  | .inr (.inl (.inl i)) => if i = 0 then 1 else 0
  | .inr (.inl (.inr y)) => if y = 0 then 0 else if y = 1 then 2 else 1
  | .inr (.inr (.inl i)) => if i = 0 then 0 else 1
  | .inr (.inr (.inr z)) => if z = 0 then 2 else if z = 1 then 0 else 1

def p₂ : Node 1 → ℤ
  | .inl (.inl none) => -2
  | .inl (.inl (some x)) => if x = 0 then 0 else if x = 1 then -2 else -1
  | .inl (.inr _) => -1
  | .inr (.inl (.inl i)) => if i = 0 then 0 else 1
  | .inr (.inl (.inr y)) => if y = 0 then 0 else if y = 1 then 1 else 2
  | .inr (.inr (.inl i)) => if i = 0 then 1 else 0
  | .inr (.inr (.inr z)) => if z = 0 then 1 else if z = 1 then 0 else 2

def l₁ : Certificate 1 :=
  [(.inl (.inl (some 1,1)),1),(.inl (.inl (some 2,1)),2),(.inl (.inl (none,0)),3),
   (.inl (.inr (.inl (some 0,0))),1),(.inl (.inr (.inl (some 0,1))),2),
   (.inl (.inr (.inl (some 1,0))),1),(.inl (.inr (.inl (some 1,1))),1),
   (.inl (.inr (.inl (some 2,0))),1),(.inr (.inr 1),2),(.inr (.inr 2),1)]

def l₂ : Certificate 1 :=
  [(.inl (.inl (some 0,0)),1),(.inl (.inl (some 2,0)),1),(.inl (.inl (some 2,1)),1),
   (.inl (.inl (none,0)),1),(.inl (.inl (none,1)),2),
   (.inl (.inr (.inl (some 0,1))),2),(.inl (.inr (.inl (some 1,0))),2),
   (.inl (.inr (.inl (some 1,1))),1),(.inl (.inr (.inl (some 2,0))),1),
   (.inr (.inl 1),1),(.inr (.inl 2),2)]

lemma maximum_two_thirds (e : PairB 1) (p : Node 1 → ℤ) (l : Certificate 1)
    (hs : ∑ v, p v = 2)
    (hc : ∀ i : Edge 1, (if i = .inr e then 3 else 0) ≤ cost p (edge 1 i))
    (hp : ∀ v, checkSum 1 l v = 3) (he : weight l (.inr e) = 2) :
    IsGreatest {a : ℝ | ∃ b ∈ projection (1:T 1), b e = a} (2/3) := by
  refine ⟨⟨projectB 1 ℝ (normalize l 3),⟨_,certified (by decide) hp,rfl⟩,?_⟩,?_⟩
  · change ((3:ℕ):ℝ)⁻¹ * weight l (.inr e) = 2/3
    rw [he]
    norm_num
  · rintro a ⟨b,hb,rfl⟩
    exact dual_bound _ _ p hs hc hb

theorem small_maxima :
    IsGreatest {a : ℝ | ∃ b ∈ projection (1:T 1), b (.inr 1) = a} (2/3) ∧
    IsGreatest {a : ℝ | ∃ b ∈ projection (1:T 1), b (.inl 2) = a} (2/3) := by
  exact ⟨maximum_two_thirds _ p₁ l₁ (by decide) (by decide) (by decide) (by decide),
    maximum_two_thirds _ p₂ l₂ (by decide) (by decide) (by decide) (by decide)⟩

theorem proper_projection : projection (1:T 1) ≠ simplex 1 := by
  intro he
  let b : PairB 1 → ℝ := Pi.single (.inr 1) 1
  have hb : b ∈ projection (1:T 1) := by
    rw [he]
    constructor
    · change (∑ i, b i) = 1
      simp [b,Pi.single_apply]
    · intro i
      simp only [b,Pi.single_apply]
      split <;> norm_num
  have h := small_maxima.1.2 (show (1:ℝ) ∈ {a : ℝ | ∃ v ∈ projection (1:T 1), v (.inr 1) = a}
    from ⟨b,hb,by simp [b]⟩)
  norm_num at h


end Primrose.Pruning
