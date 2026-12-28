module

public import Damage
public import Fractional

@[expose] public section

/-! Weighted maximum principle for neutral incidence. The row weight differs
from the column weight even when all three box caps are one. -/
namespace Primrose.Slack
open Finset Balance
def Box (t c cap rate value : ℚ) : Prop :=
  -rate*c ≤ value ∧ value ≤ cap*t + rate*c

def Safe (n : ℕ) (t c cap rate v : ℚ) : Prop :=
  0 < c → -(n:ℚ)*rate*c < v + t ∧ v+t < n*(cap*t + rate*c)

theorem safe_of {n : ℕ} {t c D W U cap rate v : ℚ} (ht : 0 ≤ t)
    (h : -D*t-W*c ≤ v ∧ v ≤ U*t+W*c) (lo : D ≤ 1)
    (hi : U+1 ≤ n*cap) (speed : W < n*rate) : Safe n t c cap rate v := by
  intro hc
  have h₁ := mul_le_mul_of_nonneg_right lo ht
  have h₂ := mul_le_mul_of_nonneg_right hi ht
  have h₃ := mul_lt_mul_of_pos_right speed hc
  constructor <;> linarith only [h₁,h₂,h₃,h.1,h.2]

theorem expand {t c cap rate v a b : ℚ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (h1 : cap ≤ a) (h2 : rate ≤ b) (hv : Box t c cap rate v) :
    Box t c a b v := by
  have h := mul_le_mul_of_nonneg_right h1 ht
  have g := mul_le_mul_of_nonneg_right h2 hc
  constructor <;> linarith only [h,g,hv.1,hv.2]

theorem maximum {J : Type} [Fintype J] [Nonempty J] {n : ℕ} {t : ℚ}
    {p cap rate : J → ℚ} (speed : ∀ j, 0 < rate j)
    (bound : ∀ c : ℚ, 0 < c → (∀ j, Box t c (cap j) (rate j) (p j)) →
      ∀ j, Safe n t c (cap j) (rate j) ((n:ℚ)*p j - t)) :
    ∀ j, Box t 0 (cap j) (rate j) (p j) := by
  classical
  let f := fun j => max (-p j/rate j) ((p j - cap j*t)/rate j)
  obtain ⟨u,_,hu⟩ := exists_max_image univ f univ_nonempty
  let c := f u
  have bx : ∀ j, Box t c (cap j) (rate j) (p j) := by
    intro j
    have h := hu j (mem_univ j)
    change max _ _ ≤ c at h
    obtain ⟨e1,e2⟩ := max_le_iff.mp h
    have e₁ := (div_le_iff₀ (speed j)).mp e1
    have e₂ := (div_le_iff₀ (speed j)).mp e2
    constructor <;> linarith only [e₁,e₂]
  have le : c ≤ 0 := by
    by_contra! big
    obtain ⟨lo,hi⟩ := bound c big bx u big
    have h : c = -p u/rate u ∨ c = (p u - cap u*t)/rate u := max_choice _ _
    rcases h with h|h
    · have e := (eq_div_iff (speed u).ne').mp h
      linarith only [lo, congrArg (fun a : ℚ => n*a) e]
    · have e := (eq_div_iff (speed u).ne').mp h
      linarith only [hi, congrArg (fun a : ℚ => n*a) e]
  intro j
  have neg := mul_nonpos_of_nonneg_of_nonpos (speed j).le le
  constructor <;> linarith only [neg,(bx j).1,(bx j).2]

def beta (s : ℕ) : ℚ := (2*s+2:ℚ)/(2*s+3:ℚ)
def height (s r : ℕ) : ℚ := if r=0 then 1 else 1+1/((s:ℚ)+1)

lemma bpos (s : ℕ) : 0 < beta s := by unfold beta; positivity
lemma bless (s : ℕ) : beta s < 1 := by
  unfold beta
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
lemma bkey (s : ℕ) : beta s*(2*s+3:ℚ) = 2*s+2 := by
  unfold beta; rw [div_mul_cancel₀ _ (by positivity)]
lemma height_ge (s r : ℕ) : 1 ≤ height s r := by
  unfold height
  split
  · exact le_rfl
  · linarith [show (0:ℚ) ≤ 1/((s:ℚ)+1) by positivity]
lemma hkey (s : ℕ) {r : ℕ} (hr : r ≠ 0) : height s r * ((s:ℚ)+1) = s+2 := by
  rw [height,ite_eq_right hr,add_mul,div_mul_cancel₀ _ (by positivity)]
  ring

/-- The generic range includes m = 4r+3u+3. The two other alternatives
are the pure-deletion cases, respectively with or without a changed row. -/
def Enough (n s r : ℕ) (exceptional : Bool) : Prop :=
    3*(s+1) ≤ n ∨
    (r = 0 ∧ 3*s+2 ≤ n ∧ 0 < s) ∨
    (r = 0 ∧ exceptional = false ∧ 3*s+1 ≤ n)

lemma row_est {n s r : ℕ} {exceptional : Bool} (h : Enough n s r exceptional) :
    s*(1+2*height s r)+1 ≤ (n:ℚ) ∧
    s*(beta s+2*height s r) < n * beta s := by
  have nt : (3:ℚ)*s+1 ≤ n := by
    exact_mod_cast (show 3*s+1 ≤ n by unfold Enough at h;omega)
  have b := bkey s
  have low := mul_le_mul_of_nonneg_right nt (bpos s).le
  by_cases hr : r = 0
  · rw [hr, height, ite_eq_left rfl]
    constructor
    · linarith
    · linarith [bless s]
  have h' : 3*(s+1) ≤ n := by unfold Enough at h;omega
  have n' : 3*((s:ℚ)+1) ≤ n := by exact_mod_cast h'
  have hmul := mul_le_mul_of_nonneg_right n' (bpos s).le
  have hh := hkey s hr
  have big : 1 < height s r := by
    rw [height,ite_eq_right hr]
    linarith [show (0:ℚ)<1/((s:ℚ)+1) by positivity]
  constructor <;> linarith only [n',hmul,hh,big,b]

lemma ordinary_est {n s r D : ℕ} {e : Bool} (h : Enough n s r e)
    (hsr : r ≤ s) (hD : D ≤ 1) (hFalse : e = false → D = 0) :
    ((s:ℚ)*2 + (s+D:ℚ)*height s r)+1 ≤ n ∧
    ((s:ℚ)*(1+beta s)+(s+D:ℚ)*height s r+D) < n := by
  have hd : (D:ℚ) ≤ 1 := by exact_mod_cast hD
  have b := mul_le_mul_of_nonneg_left (bless s).le (show (0:ℚ) ≤ s by positivity)
  have b' := fun (hp : 0<s) => mul_lt_mul_of_pos_left (bless s) (show (0:ℚ) < s by exact_mod_cast hp)
  rcases h with h|⟨rfl,h,hp⟩|⟨rfl,ef,h⟩
  · have hn : 3*((s:ℚ)+1) ≤ n := by exact_mod_cast h
    by_cases hr : r = 0
    · rw [hr,height,ite_eq_left rfl]
      constructor <;> linarith
    · have h1 := hkey s hr
      have h2 := mul_le_mul_of_nonneg_right hd (le_trans (by norm_num) (height_ge s r))
      have hs : 0 < s := by omega
      constructor <;> linarith only [hn,h1,h2,b' hs,hd]
  · rw [height,ite_eq_left rfl]
    have hn : 3*(s:ℚ)+2 ≤ n := by exact_mod_cast h
    constructor <;> linarith [b' hp]
  · rw [hFalse ef,height,ite_eq_left rfl]
    have hn : 3*(s:ℚ)+1 ≤ n := by exact_mod_cast h
    push_cast
    constructor <;> linarith

lemma tall_est {n s r : ℕ} {e : Bool} (h : Enough n s r e) (hr : r ≠ 0)
    :
    ((s:ℚ)+1)*(height s r + 1 + height s r)+1 ≤ n*height s r ∧
    ((s:ℚ)+1)*(height s r + beta s + height s r) < n*height s r := by
  have hn : 3*((s:ℚ)+1) ≤ n := by exact_mod_cast (show 3*(s+1) ≤ n by unfold Enough at h;omega)
  have ht := mul_le_mul_of_nonneg_right hn (le_trans (by norm_num) (height_ge s r))
  have hb := mul_lt_mul_of_pos_left (bless s) (show 0 < (s:ℚ)+1 by positivity)
  have hh := hkey s hr
  constructor <;> linarith only [ht,hb,hh]
end Primrose.Slack
