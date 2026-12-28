module

public import Threshold

@[expose] public section

namespace Primrose
open Finset Ten

/-- Threshold considered uniformly over all groups of the indicated
order or larger. This predicate concerns rank only, with no further damage. -/
def RankCut (r n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V],
    n ≤ Fintype.card V → ∀ (a : V → V) (b : V) (S : V → Finset V)
    (T : Finset V) (y z : V → V),
    (∀ i, i ≠ b → a i = i) → (∀ i,0 ∈ S i) → T.card=r →
    legal a S T y z → realRank a T y z Damage.empty

def rankFloor (r : ℕ) := max (4*r) (3*r+2) + 1

theorem rank_cutoff (r : ℕ) : IsLeast {n | RankCut r n} (rankFloor r) := by
  constructor
  · intro V _ _ _ h a b S T y z ha hz size legal
    unfold rankFloor at h
    exact (rank_sharp_upper hz (Equiv.refl _) b ha legal Damage.zero_budget
      (by omega) (by omega)).1
  intro n h
  change RankCut r n at h
  unfold rankFloor
  by_contra! bad
  by_cases z : r=0
  · subst r
    obtain ⟨m,near,pin,obs⟩ := Sharp.Two.counterexample id id
    apply obs
    apply h _ (by omega) _ 1 _ ∅ _ _ near _ card_empty pin
    exact fun _ => mem_singleton_self _
  by_cases one : r=1
  · subst r
    obtain ⟨m,count,near,hz,_,pin,obs⟩ := Sharp.Five.counterexample
    exact obs (h _ (by omega) _ 0 _ _ _ _ near hz count pin)
  have hr : 2≤r := by omega
  let : NeZero r := ⟨by omega⟩
  obtain ⟨S,y,z,m,ct,hz,hl,_,_,obs,_⟩ := Sharp.Klein.counterexample r hr
  apply obs
  apply h _ (by omega) _ 0 _ _ _ _ (fun _ _ => rfl) hz ct hl

theorem rank_values (r : ℕ) (h : 2≤r) :
    rankFloor 0 = 3 ∧ rankFloor 1 = 6 ∧ rankFloor r = 4*r+1 := by
  unfold rankFloor
  omega

/-- A pure edge threshold for near permutations and a different one
for permutations. Includes strict positivity on the full surviving support. -/
theorem proposition12 {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    [AddCommGroup V] {a : I → V} {S : I → Finset V} {R : I → V → V → Prop} {u : ℕ}
    (e : I ≃ V) (b : I) (ha : ∀ i, i ≠ b → a i=e i) (hz : ∀ i,0∈S i)
    (hu : Damage.budget R u) (pos : 1 ≤ u)
    (size : 3*u+2 ≤ Fintype.card V ∨ (a = e ∧ 3*u < Fintype.card V)) :
    realRank a ∅ (fun _ => 0) (fun _ => 0) R ∧
    Damage.positive a S ∅ (fun _ => 0) (fun _ => 0) R := by
  rcases size with h|⟨rfl,h⟩
  · exact ⟨pure_rank e b ha hu pos h,positive_pure hz e b ha hu pos h⟩
  · exact ⟨bijective_rank e hu h,positive_bijective hz e hu h⟩

/-- Rank and positivity for the two distinct ranges give an exact
best additive constant under the second, purely physical guarantee. -/
theorem both_endpoints :
    IsLeast {C : ℤ | Joint C} 3 ∧ IsLeast {C : ℤ | Pure C} 2 :=
  ⟨lemma5_least,proposition12_least⟩

end Primrose
