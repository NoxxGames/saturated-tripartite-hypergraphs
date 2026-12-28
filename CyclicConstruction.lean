module

public import CyclicRows
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-!
# Cyclic constructions at prescribed depth (v10, Theorem 1)

A single cutoff between the interval and box gives allowance excess
at most 14 * (Nat.sqrt m + k), strengthening the displayed constant 32.
The theorem provides the finite data to the shared physical transfer.
-/

namespace Primrose
open Finset Ten

namespace Cyclic
variable {m : ℕ} [NeZero m] {k a b w : ℕ}

def interval (h : w + 3 < m) : Profile m w where
  B := low m 1
  S := low m (w+1)
  small := by omega
  sum := split_low (by omega)
  lowStep := by
    intro z
    rw [Nat.add_comm w 1]
    exact low_erosion (by omega) z
  highStep := low_erosion (by omega)
  cap := by
    intro z hz
    have := (in_low _).mp hz
    omega
  zero := low_zero _ _
  oneMore := by rw [low_size (by omega)];omega
  gen := gen_one (one_low (by omega) le_rfl)

def rectangle (h : Fits m a b) (co : a.Coprime m) : Profile m (a-2) where
  B := high m a b
  S := box m a b
  small := by have := h.a_lt;have := h.ha;omega
  sum := h.factor
  lowStep := h.erode_low
  highStep := h.erode_high
  cap := h.inside
  zero := h.high_zero
  oneMore := by rw [h.card_high];have := h.hb;omega
  gen := gen_coprime h.high_gen co

theorem intervals (hm : 11 ≤ m) (hk : 2 ≤ k) (hsize : 4*k+3 ≤ m) :
    ∃ R, Good m k R ∧ (∑ i, (R i).card) = m + (m-2) := by
  let P := interval (m:=m) (w:=k-1) (by omega)
  obtain ⟨R,g,c⟩ := P.build (by omega) hk (by omega) le_rfl
  have hb : P.B.card = 2 := low_size (by omega : 1<m)
  have hs : P.S.card = k-1+1+1 := low_size (by omega : k-1+1<m)
  rw [hb,hs] at c
  exact ⟨R,g,by omega⟩

/-- The exact box excess. The statement holds with arbitrary nonnegative
remainder s and is useful with the small-side parameters of Theorem 11. -/
theorem rectangles {s : ℕ} (h : Fits m a b) (co : a.Coprime m)
    (hsize : k+1 ≤ m) (hk : 2 ≤ k) (hw : k-1 ≤ a-2) (hm : a*b+s=m) :
    ∃ R, Good m k R ∧ (∑ i, (R i).card) = m + (2*a+2*b+s-6) := by
  have ha := h.ha
  have hb := h.hb
  let P := rectangle h co
  obtain ⟨R,g,c⟩ := P.build (by omega) hk hsize hw
  have h1 : P.B.card = b-1 := h.card_high
  have h2 : P.S.card = (a-1)*(b-1) := h.card_box
  have h3 : (a-1)*(b-1) + a + b = a*b+1 := by
    have e1 : a = (a-1)+1 := by omega
    have e2 : b = (b-1)+1 := by omega
    conv_rhs => rw [e1, e2]
    nlinarith [show a-1+1=a by omega,show b-1+1=b by omega]
  rw [h1,h2] at c
  exact ⟨R,g,by omega⟩

omit [NeZero m] in
theorem two_primes {N : ℕ} (hn : 0 < N) (hm : 0 < m) (large : m < N*N) :
    ∃ a : ℕ, N < a ∧ a ≤ 4*N ∧ a.Coprime m := by
  obtain ⟨p,pp,hp,up⟩ := Nat.exists_prime_lt_and_le_two_mul N hn.ne'
  obtain ⟨q,pq,hq,uq⟩ := Nat.exists_prime_lt_and_le_two_mul (2*N) (by omega)
  by_cases hp' : p ∣ m
  · refine ⟨q,by omega,by omega,pq.coprime_iff_not_dvd.mpr ?_⟩
    intro hq'
    have hco := (Nat.coprime_primes pp pq).mpr (by omega)
    have a := Nat.le_of_dvd hm (hco.mul_dvd_of_dvd_of_dvd hp' hq')
    have b := Nat.mul_le_mul (show N ≤ p by omega) (show N ≤ q by omega)
    omega
  · exact ⟨p,hp,by omega,pp.coprime_iff_not_dvd.mpr hp'⟩

/-- Either use the interval, or the rectangle with two candidate primes.
No transition at a fixed numerical side length is needed. -/
theorem budget (hm : 11 ≤ m) (hk : 2 ≤ k) (hsize : 4*k+3 ≤ m) :
    ∃ R, Good m k R ∧ (∑ i, (R i).card) ≤ m + 14 * (Nat.sqrt m + k) := by
  let N := max (Nat.sqrt m + 1) (k+2)
  have hr : 2 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
  have lo : Nat.sqrt m + 1 ≤ N := le_max_left _ _
  have lk : k + 2 ≤ N := le_max_right _ _
  have upper : N ≤ Nat.sqrt m + k := max_le (by omega) (by omega)
  by_cases cutoff : 12*N ≤ m
  · have hs : m < N*N := (Nat.lt_succ_sqrt _).trans_le (Nat.mul_le_mul lo lo)
    obtain ⟨a,ha,ua,co⟩ := two_primes (by omega) (by omega) hs
    let b := m / a
    let s := m % a
    have ap : 0 < a := by omega
    have hfit : Fits m a b := by
      refine ⟨by omega, (Nat.le_div_iff_mul_le ap).mpr (by omega), Nat.mul_div_le m a⟩
    have hb : b ≤ Nat.sqrt m := by
      have ml : m < (Nat.sqrt m + 1)*a :=
        (Nat.lt_succ_sqrt _).trans_le (Nat.mul_le_mul_left _ (by omega))
      have h : b < Nat.sqrt m + 1 := (Nat.div_lt_iff_lt_mul ap).mpr ml
      omega
    have hrem : s < a := Nat.mod_lt m ap
    obtain ⟨R,g,ct⟩ := rectangles (s:=s) hfit co (by omega) hk (by omega) (Nat.div_add_mod _ _)
    exact ⟨R,g,by omega⟩
  · obtain ⟨R,g,ct⟩ := intervals hm hk hsize
    exact ⟨R,g,by omega⟩

end Cyclic

open Cyclic

/-- Allowance families and placement for §4 with allowance excess at most
14 times the floor-root plus k. -/
theorem cyclic_construction14 (m k : ℕ) [NeZero m]
    (hm : 11 ≤ m) (hk : 2 ≤ k) (hsize : 4*k+3 ≤ m) :
    ∃ (a : ZMod m → ZMod m) (S : ZMod m → Finset (ZMod m)) (b : ZMod m),
      (∀ i, i ≠ b → a i = i) ∧
      (∀ i, 0 ∈ S i) ∧ saturated S univ (Ten.target a) ∧ completePairs a S ∧
      (special S univ).card = k+1 ∧
      (∀ i ∈ special S univ, AddSubgroup.closure (S i : Set (ZMod m)) = ⊤) ∧
      (∑ i, (S i).card) ≤ m + 14 * (Nat.sqrt m + k) := by
  obtain ⟨S,⟨hz,hs,h1,ht,hgen⟩,hcount⟩ := Cyclic.budget hm hk hsize
  refine ⟨Construction.change (-1), S, 0, fun i hi => Construction.outside _ hi,
    hz, ?_, Construction.complete _ hz (one_not_zero (by omega)) h1, ht,hgen,hcount⟩
  rwa [Construction.target_change]

/-- The paper's constant 32 already holds with the integral floor root. -/
theorem cyclic_construction (m k : ℕ) [NeZero m]
    (hm : 11 ≤ m) (hk : 2 ≤ k) (hsize : 4*k+3 ≤ m) :
    ∃ (a : ZMod m → ZMod m) (S : ZMod m → Finset (ZMod m)) (b : ZMod m),
      (∀ i, i ≠ b → a i = i) ∧
      (∀ i, 0 ∈ S i) ∧ saturated S univ (Ten.target a) ∧ completePairs a S ∧
      (special S univ).card = k+1 ∧
      (∀ i ∈ special S univ, AddSubgroup.closure (S i : Set (ZMod m)) = ⊤) ∧
      (∑ i, (S i).card) ≤ m + 32 * (Nat.sqrt m + k) := by
  obtain ⟨a,S,b,ha,hz,hs,hpair,ht,hgen,hcount⟩ := cyclic_construction14 m k hm hk hsize
  exact ⟨a,S,b,ha,hz,hs,hpair,ht,hgen,by omega⟩

end Primrose
