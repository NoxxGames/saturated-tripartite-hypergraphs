module

public import Theorem11
public import Endpoints

@[expose] public section

namespace Primrose
open Finset Ten
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V] {a : I → V} {S : I → Finset V}

/- Every complete row chart has a full-support fractional matching
before any removal, irrespective of baseline multiplicities. -/
omit [DecidableEq I] in
theorem intact_fractional (card : Fintype.card I = Fintype.card V)
    (h0 : ∀ i,(S i).Nonempty) : fractional true a S univ univ univ := by
  classical
  let m := Fintype.card V
  have mp : 0 < m := Fintype.card_pos
  let weight := fun i => ((m:ℚ)*(S i).card)⁻¹
  let D := fun i (g : V) => if g∈S i then weight i else 0
  let w := fun i b c => D i (offset a i b c)
  have total (i : I) : ∑ g,D i g = (m:ℚ)⁻¹ := by
    have pos := card_pos.mpr (h0 i)
    have nd : ((S i).card:ℚ) ≠ 0 := by positivity
    unfold D weight
    rw [← sum_filter, sum_const,nsmul_eq_mul]
    have h : (univ.filter fun g => g∈S i)=S i := by ext; simp
    rw [h,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ nd,one_mul]
  have r (i : I) (b : V) : ∑ c,w i b c = (m:ℚ)⁻¹ := by
    rw [← total i]
    exact ((Equiv.subRight b).trans (Equiv.subRight (a i))).sum_comp (D i)
  have s (i : I) (c : V) : ∑ b,w i b c = (m:ℚ)⁻¹ := by
    rw [← total i]
    exact ((Equiv.subLeft c).trans (Equiv.subRight (a i))).sum_comp (D i)
  have nonzero : (m:ℚ) ≠ 0 := by positivity
  refine ⟨w,?_,?_,?_,?_⟩
  · intro i _ b _ c _
    have pos := card_pos.mpr (h0 i)
    have hp : 0 < weight i := by unfold weight; positivity
    by_cases h : offset a i b c ∈ S i
    · simpa [w,D,h,member] using And.intro hp.le hp
    simp [w,D,h,member]
  · intro i _
    simp only [r,sum_const,nsmul_eq_mul,card_univ]
    exact mul_inv_cancel₀ nonzero
  · intro b _
    simp only [r,sum_const,nsmul_eq_mul,card_univ,card]
    exact mul_inv_cancel₀ nonzero
  · intro c _
    simp only [s,sum_const,nsmul_eq_mul,card_univ,card]
    exact mul_inv_cancel₀ nonzero

/- The leading coefficient one follows already by projection. -/
omit [AddCommGroup V] [Fintype V] [DecidableEq V] in
theorem shadow_floor (H : I → I → I → Prop) (hc : Host.complete H) :
    Fintype.card I ^ 2 ≤ (Host.edges H).card := by
  classical
  have eq : (Host.edges H).image (fun t => (t.1,t.2.1)) = univ := by
    apply eq_univ_of_forall
    rintro ⟨i,j⟩
    obtain ⟨k,h⟩ := hc.1 i j
    exact mem_image.mpr ⟨(i,j,k),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have bd := card_image_le (s:= Host.edges H)
    (f:= fun t => (t.1,t.2.1))
  rwa [eq,card_univ,Fintype.card_prod,← pow_two] at bd

/-- Real-valued version of Theorem 1 including sharp first failure. -/
theorem theorem1_real (m k : ℕ) [NeZero m] (hm : 11 ≤ m) (hk : 2 ≤ k)
    (hr : k ≤ (m-3)/4) :
    ∃ (a : ZMod m → ZMod m) (S : ZMod m → Finset (ZMod m)),
      Resistant a S k ∧ (m:ℝ)^2 ≤ (edges a S).card ∧
      ((edges a S).card:ℝ) ≤ (m:ℝ)^2 + 14*((m:ℝ)^(3/2:ℝ)+m*k) := by
  obtain ⟨a,S,h,bd⟩ := theorem1 m k hm hk hr
  have lo := shadow_floor _ (Host.ordinary_complete h.2.1)
  rw [ZMod.card,Host.ordinary_edges] at lo
  refine ⟨a,S,h,by exact_mod_cast lo,?_⟩
  have root : (m.sqrt:ℝ) ≤ Real.sqrt m := by
    have h2 := Real.sqrt_le_sqrt (show (m.sqrt:ℝ)^2 ≤ m by
      rw [pow_two]; exact_mod_cast Nat.sqrt_le m)
    rwa [Real.sqrt_sq (by positivity)] at h2
  have exp : (m:ℝ)^(3/2:ℝ) = m * Real.sqrt m := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num,Real.rpow_add (by positivity),
      Real.rpow_one,Real.sqrt_eq_rpow]
  have up : ((edges a S).card:ℝ) ≤ (m:ℝ)^2+14*m*(m.sqrt+k:ℝ) := by exact_mod_cast bd
  rw [exp]
  nlinarith [mul_le_mul_of_nonneg_left root (show (0:ℝ) ≤ m by positivity)]

/-- Explicit comparison in Theorem 2 for dimension five. -/
theorem side_thirty_two :
    IsLeast (strategicSpectrum (Rows 5) (Binary 5) 5) 1408 ∧
    IsLeast (universalSpectrum (Rows 5) (Binary 5) 5) 1664 ∧
    IsGreatest (depths (Rows 5) (Binary 5)) 4 :=
  ⟨(theorem2 5 (by decide)).strategicMin,(theorem2 5 (by decide)).universalMin,
    (theorem2 5 (by decide)).maxDepth⟩

end Primrose
