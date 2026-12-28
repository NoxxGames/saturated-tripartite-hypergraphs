module

public import PotentialTen

@[expose] public section

/-!
# Signed sufficiency for the unpadded displacement system, with no further damage

Only the signed part of Lemma 5 is at issue here. The image of the masked
integer incidence map is an additive subgroup of all three vertex margins.
Applying the potential identity in the quotient puts the demanded margins
in the image, yielding a single actual integral array on the residual.
-/
namespace Primrose
open Finset

namespace Ten

abbrev Margins (I V : Type) := (I → ℤ) × (V → ℤ) × (V → ℤ)
abbrev Weights (I V : Type) := I → V → V → ℤ

variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
variable [AddCommGroup V]
variable {a : I → V} {S : I → Finset V} {T : Finset I} {y z : I → V}

/-- Disallowed slots are simply zeroed before computing the three margins. -/
def mask (a : I → V) (S : I → Finset V) (T : Finset I) (y z : I → V)
    (w : Weights I V) : Weights I V :=
  fun i b c => if i ∉ T ∧ b ∉ T.image y ∧ c ∉ T.image z ∧ offset a i b c ∈ S i
    then w i b c else 0

def marginal (w : Weights I V) : Margins I V :=
  (fun i => ∑ b, ∑ c, w i b c,
   fun b => ∑ i, ∑ c, w i b c,
   fun c => ∑ i, ∑ b, w i b c)

/-- Integer incidence homomorphism, on the full coordinate array with residual mask. -/
def incidence (a : I → V) (S : I → Finset V) (T : Finset I) (y z : I → V) :
    Weights I V →+ Margins I V :=
  AddMonoidHom.mk' (fun w => marginal (mask a S T y z w)) (by
    intro v w
    have h : mask a S T y z (v+w) = mask a S T y z v + mask a S T y z w := by
      funext i b c
      simp only [mask, Pi.add_apply]
      split <;> simp
    rw [h]
    simp only [marginal, Pi.add_apply, sum_add_distrib, Prod.mk_add_mk, Pi.add_def])

def δ (i : I) (b c : V) : Weights I V :=
  fun j u v => if j = i then (if u = b then (if v = c then 1 else 0) else 0) else 0

def rowG (i : I) : Margins I V := (Pi.single i 1, 0, 0)
def colG (b : V) : Margins I V := (0, Pi.single b 1, 0)
def symG (c : V) : Margins I V := (0, 0, Pi.single c 1)

omit [AddCommGroup V] in
theorem marginal_delta (i : I) (b c : V) :
    marginal (δ i b c) = rowG i + colG b + symG c := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext u <;>
    simp [marginal, δ, rowG, colG, symG, Pi.single_apply, sum_ite_irrel]

omit [Fintype I] [Fintype V] in
theorem mask_delta {i : I} {b c : V} (hi : i ∉ T) (hb : b ∉ T.image y)
    (hc : c ∉ T.image z) (hd : offset a i b c ∈ S i) :
    mask a S T y z (δ i b c) = δ i b c := by
  funext j u v
  by_cases h : j = i ∧ u = b ∧ v = c
  · obtain ⟨rfl,rfl,rfl⟩ := h
    simp [mask,hi,hb,hc,hd]
  · have he : δ i b c j u v = 0 := by
      by_cases e : j = i
      · by_cases e' : u = b
        · have e'' : v ≠ c := fun eq => h ⟨e,e',eq⟩
          simp [δ,e,e',e'']
        · simp [δ,e']
      · simp [δ,e]
    simp [mask,he]

theorem column_mem {i : I} {b c : V} (hi : i ∉ T) (hb : b ∉ T.image y)
    (hc : c ∉ T.image z) (hd : offset a i b c ∈ S i) :
    rowG i + colG b + symG c ∈ (incidence a S T y z).range := by
  refine ⟨δ i b c, ?_⟩
  change marginal (mask a S T y z (δ i b c)) = _
  rw [mask_delta hi hb hc hd, marginal_delta]

def demand (T : Finset I) (y z : I → V) : Margins I V :=
  (fun i => if i ∈ T then 0 else 1,
   fun b => if b ∈ T.image y then 0 else 1,
   fun c => if c ∈ T.image z then 0 else 1)

omit [AddCommGroup V] in
theorem demand_columns (T : Finset I) (y z : I → V) :
    demand T y z = (∑ i ∈ univ \ T, rowG i) +
      (∑ b ∈ univ \ T.image y, colG b) +
      (∑ c ∈ univ \ T.image z, symG c) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext u <;>
    simp [demand, rowG, colG, symG, Prod.fst_sum, Prod.snd_sum,
      Finset.sum_apply, Pi.single_apply] <;> split <;> simp

theorem range_signed (h : demand T y z ∈ (incidence a S T y z).range) :
    signed a S T y z := by
  obtain ⟨w,hw⟩ := AddMonoidHom.mem_range.mp h
  change marginal (mask a S T y z w) = demand T y z at hw
  refine ⟨mask a S T y z w, ?_, ?_, ?_, ?_⟩
  · intro i b c hn
    by_contra hbad
    exact hn (by unfold mask; rw [ite_eq_right hbad])
  · exact congrFun (congrArg Prod.fst hw)
  · exact congrFun (congrArg (fun x => x.2.1) hw)
  · exact congrFun (congrArg (fun x => x.2.2) hw)

theorem signed_of_charge (e : I ≃ V) (b : I) (ha : ∀ i, i ≠ b → a i = e i)
    (hz : ∀ i, 0 ∈ S i) (hlegal : legal a S T y z)
    (hsize : 4 * T.card + 3 ≤ Fintype.card V)
    (hcharge : target a - (∑ i ∈ T, offset a i (y i) (z i)) ∈ generated S (univ \ T)) :
    signed a S T y z := by
  let A := (incidence a S T y z).range
  let p := QuotientAddGroup.mk' A
  let f := fun i : I => p (rowG i)
  let g := fun x : V => p (colG x)
  let l := fun x : V => -p (symG x)
  have rel : ∀ i ∉ T, ∀ u ∉ T.image y, ∀ v ∉ T.image z, offset a i u v ∈ S i →
      f i + g u = l v := by
    intro i hi u hu v hv hoff
    have hs : p (rowG i + colG u + symG v) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (column_mem hi hu hv hoff)
    rw [map_add, map_add] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hs := potential_sum e b ha hz hlegal hsize hcharge rel
  apply range_signed
  apply (QuotientAddGroup.eq_zero_iff (N := A) _).mp
  change p (demand T y z) = 0
  rw [demand_columns, map_add, map_add, map_sum, map_sum, map_sum]
  simpa only [f,g,l,sum_neg_distrib, sub_neg_eq_add] using hs

theorem signed_iff_charge (e : I ≃ V) (b : I) (ha : ∀ i, i ≠ b → a i = e i)
    (hz : ∀ i, 0 ∈ S i) (hlegal : legal a S T y z)
    (hsize : 4 * T.card + 3 ≤ Fintype.card V) :
    signed a S T y z ↔ target a - (∑ i ∈ T, offset a i (y i) (z i)) ∈ generated S (univ \ T) :=
  ⟨signed_charge hlegal, signed_of_charge e b ha hz hlegal hsize⟩

end Ten

open Ten

variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Fintype V] [DecidableEq V]
variable [Module (ZMod 2) V] {a : I → V} {S : I → Finset V} {T : Finset I} {y z : I → V}

/-- The signed portion of Lemma 5 used in Theorem 2. No further damage. -/
theorem signed_of_space (e : I ≃ V) (b : I) (ha : ∀ i, i ≠ b → a i = e i)
    (hz : ∀ i, 0 ∈ S i) (hlegal : legal a S T y z)
    (hsize : 4 * T.card + 3 ≤ Fintype.card V)
    (hcharge : target a - (∑ i ∈ T, offset a i (y i) (z i)) ∈ space S (univ \ T)) :
    signed a S T y z :=
  signed_of_charge e b ha hz hlegal hsize (binary_le _ _ hcharge)

end Primrose
