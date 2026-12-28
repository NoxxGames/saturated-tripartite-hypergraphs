module

public import OddPath
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Uniform positive fractional margins on the cut path. -/
namespace Primrose
namespace SignedPart.Path
open Finset Ten

variable {m : ℕ} [NeZero m]

def dart (j k : ZMod m) : ℚ := if j=0 then 0 else if k=j+1 then 1 else 0
def both (j k : ZMod m) : ℚ := dart j k + dart k j
def deg (j : ZMod m) := ∑ k, both j k
def extra (j : ZMod m) := (2*((m:ℚ)-1)-deg j)/((m:ℚ)-1)
def weight (i j k : ZMod m) := if i=0 then both j k else if k=j then extra j else 0

omit [NeZero m] in
theorem dart_point (j k : ZMod m) :
    (0 < dart j k ↔ j ≠ 0 ∧ k=j+1) ∧ (dart j k = 0 ∨ dart j k = 1) := by
  by_cases h : j=0 <;> by_cases e : k=j+1 <;> simp [dart,h,e]

omit [NeZero m] in
theorem arc_value (j k : ZMod m) :
    (arc j k → 0 < both j k) ∧ (¬arc j k → both j k = 0) := by
  obtain ⟨u,v⟩ := dart_point j k
  obtain ⟨w,t⟩ := dart_point k j
  rw [both,arc,← u,← w]
  rcases v with v|v <;> rcases t with t|t <;> rw [v,t] <;> norm_num

theorem deg_le (j : ZMod m) : deg j ≤ 2 := by
  have q : (∑ k, dart k j) ≤ 1 := by
    calc
      _ ≤ ∑ k : ZMod m, (if k=j-1 then (1:ℚ) else 0) := by
        apply sum_le_sum
        intro k _
        rw [dart]
        by_cases u : k=0
        · rw [ite_eq_left u]
          split <;> norm_num
        · simp only [ite_eq_right u,show j=k+1 ↔ k=j-1 from (eq_sub_iff_add_eq.trans eq_comm).symm,le_refl]
      _ = 1 := by simp
  have p : (∑ k, dart j k) ≤ 1 := by
    by_cases hj : j=0 <;> simp [dart,hj]
  unfold deg both
  rw [sum_add_distrib]
  linarith

theorem total (m : ℕ) [NeZero m] : (∑ j : ZMod m, deg j) = 2*((m:ℚ)-1) := by
  have p : (∑ j : ZMod m, ∑ k, dart j k) = (m:ℚ)-1 := by
    have hj (j : ZMod m) : (∑ k, dart j k) = 1 - if j=0 then (1:ℚ) else 0 := by
      by_cases hn : j=0 <;> simp [dart,hn]
    simp_rw [hj]
    simp [sum_sub_distrib,ZMod.card]
  unfold deg both
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun j k => dart (m:=m) k j),p]
  ring

theorem extra_sum (hm : 3 ≤ m) : (∑ j : ZMod m, extra j) = 2*((m:ℚ)-1) := by
  have h : 3 ≤ (m : ℚ) := by exact_mod_cast hm
  simp only [extra,div_eq_mul_inv,← sum_mul,sum_sub_distrib,total,sum_const,
    card_univ,ZMod.card,nsmul_eq_mul]
  have lo : (m:ℚ)-1 ≠ 0 := by linarith
  field_simp

theorem row_total (hm : 3 ≤ m) (i : ZMod m) :
    (∑ j, ∑ k, weight i j k) = 2*((m:ℚ)-1) := by
  by_cases h : i=0
  · simpa only [weight,ite_eq_left h,deg] using total m
  · simpa [weight,h] using extra_sum hm

theorem col_total (hm : 3 ≤ m) (j : ZMod m) :
    (∑ i, ∑ k, weight i j k) = 2*((m:ℚ)-1) := by
  have h : 3 ≤ (m : ℚ) := by exact_mod_cast hm
  have lo : (m:ℚ)-1 ≠ 0 := by linarith
  have he (i : ZMod m) : ∑ k, weight i j k =
      (if i=0 then deg j - extra j else 0) + extra j := by
    by_cases u : i=0 <;> simp [weight,u,deg]
  simp_rw [he]
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [sum_ite_eq' _ _ (fun _ => _),ite_eq_left (mem_univ _)]
  unfold extra
  field_simp
  ring

theorem cut_budget : Damage.budget (cut (m:=m)) 2 := by
  classical
  have two (s : Finset (ZMod m × ZMod m)) (x y : ZMod m × ZMod m)
      (h : s ⊆ {x,y}) : s.card ≤ 2 :=
    (card_le_card h).trans (by have t := card_insert_le x ({y} : Finset _);simp at t;exact t)
  unfold Damage.budget
  constructor
  · intro i
    apply two _ (0,1) (1,0)
    rintro ⟨a,b⟩ h
    rcases (mem_filter.mp h).2.2 with ⟨x,y⟩|⟨x,y⟩
    · exact mem_insert.mpr (Or.inl (Prod.ext x y))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext x y)))
  constructor
  · intro i
    apply two _ (0,1) (0,0)
    rintro ⟨a,b⟩ h
    rcases (mem_filter.mp h).2 with ⟨x,⟨_,y⟩|⟨_,y⟩⟩
    · exact mem_insert.mpr (Or.inl (Prod.ext x y))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext x y)))
  · intro i
    apply two _ (0,0) (0,1)
    rintro ⟨a,b⟩ h
    rcases (mem_filter.mp h).2 with ⟨x,⟨y,_⟩|⟨y,_⟩⟩
    · exact mem_insert.mpr (Or.inl (Prod.ext x y))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext x y)))

theorem positive (hm : 3 ≤ m) :
    Damage.positive (base (m:=m)) choices ∅ (fun _=>0) (fun _=>0) cut := by
  have h : 3 ≤ (m : ℚ) := by exact_mod_cast hm
  apply positive_of_uniform (M:=2*((m:ℚ)-1)) (by linarith) weight _ (row_total hm) (col_total hm)
  · intro k
    have flip (i j : ZMod m) : weight i j k = weight i k j := by
      by_cases n : i=0
      · simp [weight,n,both,add_comm]
      · by_cases e : k=j
        · rw [e]
        · simp [weight,n,e,Ne.symm e]
    simp_rw [flip]
    exact col_total hm _
  · intro i j k
    rw [shape hm,weight]
    by_cases e : i=0
    · simpa [e] using arc_value j k
    have ep : 0 < extra j := div_pos (by linarith [deg_le j]) (by linarith)
    by_cases v : k=j <;> simp [e,v,ep]

end SignedPart.Path

open SignedPart.Path SignedPart Ten Finset
theorem odd_degree_two (m : ℕ) [NeZero m] (hm : 3 ≤ m) (odd : Odd m) :
    (∀ i : ZMod m, 0 ∈ choices i) ∧ Damage.budget (cut (m:=m)) 2 ∧
    target (base (m:=m)) ∈ generated choices univ ∧
    ¬unit (base (m:=m)) choices cut ∧
    Damage.positive (base (m:=m)) choices ∅ (fun _ => 0) (fun _ => 0) cut :=
  ⟨fun i => by by_cases e : i=0 <;> simp [choices,e],cut_budget,
   Path.charge m odd, unit_fails hm, Path.positive hm⟩

end Primrose
