module

public import Theorem11

@[expose] public section

/-! The finite branch of Theorem 11, counted without a search.
Here the summation variable k is the allowed depth. Its band of sides starts
at (k+1)^5. One trial for each distinct width occurs in each admissible
(side, depth, prime) triple in the v10 supplementary program. -/
namespace Primrose.Census
open Finset Ten

def trialSides (a k : ℕ) :=
  (Ico ((k+1)^5) 7776).filter fun m => Nat.Coprime a m

def widths (a k : ℕ) :=
  (range (k-1)).image fun i => (a-2)/(k-1) + if i<(a-2)%(k-1) then 1 else 0

def radices : Finset ℕ := {23,29,31}
def levels : Finset ℕ := {2,3,4}

lemma count_to {a : ℕ} (ha : Nat.Prime a) (n : ℕ) :
    ((Ico 1 (n+1)).filter fun m => Nat.Coprime a m).card + n/a = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [card_filter] at ih ⊢
    rw [sum_Ico_succ_top (by omega),Nat.succ_div (a:=n)]
    by_cases div : a ∣ n+1
    · rw [ite_eq_right (mt ha.coprime_iff_not_dvd.mp (not_not.mpr div)),ite_eq_left div]; omega
    · rw [ite_eq_left (ha.coprime_iff_not_dvd.mpr div),ite_eq_right div]; omega

lemma level_exact (k m : ℕ) :
    (243 ≤ m ∧ m < 7776 ∧ 2 ≤ k ∧ (k+1)^5 ≤ m) ↔
    (k∈levels ∧ m ∈ Ico ((k+1)^5) 7776) := by
  simp only [levels,mem_insert,mem_singleton,mem_Ico]
  constructor
  · rintro ⟨a,b,c,d⟩
    have lt : k<5 := by
      by_contra! hn
      have := Nat.pow_le_pow_left (show 6 ≤ k+1 by omega) 5
      omega
    omega
  · rintro ⟨eq,h,t⟩
    rcases eq with rfl|rfl|rfl <;> norm_num at * <;> omega

lemma trial_count (a k : ℕ) (ha : a∈radices) (hk : k∈levels) :
    (trialSides a k).card =
      (7775 - 7775/a) - (((k+1)^5-1) - ((k+1)^5-1)/a) := by
  have prime : Nat.Prime a := by
    simp only [radices,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> decide
  have h : 1 ≤ (k+1)^5 ∧ (k+1)^5 ≤ 7776 := by
    simp only [levels,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl <;> decide
  have u := count_to prime 7775
  have v := count_to prime ((k+1)^5-1)
  rw [Nat.sub_add_cancel h.1] at v
  have z := sum_Ico_consecutive (fun m => if Nat.Coprime a m then (1:ℕ) else 0) h.1 h.2
  unfold trialSides
  rw [card_filter] at u v ⊢
  have h1 := Nat.eq_sub_of_add_eq u
  have h2 := Nat.eq_sub_of_add_eq v
  rw [← h1,← h2,← z,Nat.add_sub_cancel_left]

theorem totals :
    (∑ k ∈ levels, (Ico ((k+1)^5) 7776).card) = 18936 ∧
    (∑ k ∈ levels,∑ a ∈ radices,(trialSides a k).card) = 54719 ∧
    (∑ k ∈ levels,∑ a ∈ radices,(trialSides a k).card*(widths a k).card) = 78732 := by
  let c := fun a k : ℕ => (7775 - 7775/a) - (((k+1)^5-1) - ((k+1)^5-1)/a)
  have e1 : (∑ k ∈ levels,∑ a ∈ radices,(trialSides a k).card) =
      ∑ k ∈ levels,∑ a ∈ radices,c a k :=
    sum_congr rfl (fun k hk => sum_congr rfl fun a ha => trial_count a k ha hk)
  have e2 : (∑ k ∈ levels,∑ a ∈ radices,(trialSides a k).card*(widths a k).card) =
      ∑ k ∈ levels,∑ a ∈ radices,c a k*(widths a k).card :=
    sum_congr rfl fun k hk => sum_congr rfl fun a ha => by rw [trial_count a k ha hk]
  rw [e1,e2]
  refine ⟨?_,?_⟩
  · simp_rw [Nat.card_Ico]
    decide +kernel
  unfold c
  decide +kernel

theorem all_trials (m k a : ℕ) [NeZero m] (ha : a∈radices) (hk : k∈levels)
    (valid : m∈trialSides a k) :
    ∃ (A : ZMod m → ZMod m) (S : ZMod m → Finset (ZMod m)),
      Resistant A S k ∧ (edges A S).card =
        m * (m + (2*a + 2*(m/a) + m%a - 6)) ∧
      ((edges A S).card:ℝ) ≤ (m:ℝ)^2 + 26*(m:ℝ)^(7/5:ℝ) := by
  obtain ⟨h,co⟩ := mem_filter.mp valid
  obtain ⟨hm,hi,lo,hpow⟩ := (level_exact k m).mpr ⟨hk,h⟩
  have hA : 23 ≤ a ∧ a ≤ 31 := by
    simp only [radices,mem_insert,mem_singleton] at ha
    omega
  have hK : k ≤ 4 := by simp only [levels,mem_insert,mem_singleton] at hk;omega
  have hd : 7 ≤ m/a := (Nat.le_div_iff_mul_le (by omega : 0<a)).mpr (by omega)
  have hfit : Cyclic.Fits m a (m/a) := ⟨by omega,by omega,Nat.mul_div_le _ _⟩
  obtain ⟨S,⟨hz,hs,h1,ct,gen⟩,count⟩ := Cyclic.rectangles hfit co (by omega)
    lo (by omega) (Nat.div_add_mod m a)
  let A := Construction.change (-1 : ZMod m)
  have sat : saturated S univ (target A) := by
    rw [show target A = _ from Construction.target_change _]
    exact hs
  have pair := Construction.complete (-1) hz (Cyclic.one_not_zero (by omega)) h1
  have rr := transfer_special (Equiv.refl _) 0 (a:=A) (fun _ ni => Construction.outside _ ni)
    hz sat pair (by rw [ZMod.card];omega) ct gen
  have rem := Nat.mod_lt m (show 0 < a by omega)
  have cmp := (Nat.mul_le_mul_right (m/a) hA.1).trans (Nat.mul_div_le m a)
  have ef := Scaling.smallFifth (e:=2*a+2*(m/a)+m%a-6) hm hi (by omega)
  refine ⟨A,S,rr,?_⟩
  rw [edges_card,ZMod.card,count]
  exact ⟨rfl,Scaling.smallEdgeReal le_rfl ef⟩

theorem at_243 :
    ∃ (A : ZMod 243 → ZMod 243) (S : ZMod 243 → Finset (ZMod 243)),
      Resistant A S 2 ∧ (edges A S).card=76788 ∧ 243^3-(edges A S).card=14272119 ∧
      (243^3-(edges A S).card)/243=58733 := by
  have valid : 243 ∈ trialSides 23 2 := mem_filter.mpr
    ⟨mem_Ico.mpr ⟨by decide,by decide⟩,by decide⟩
  obtain ⟨a,S,r,h,_⟩ := all_trials 243 2 23 (by decide) (by decide) valid
  refine ⟨a,S,r,?_⟩
  rw [h]
  decide

end Primrose.Census
