module

public import QuantDeficit

@[expose] public section

/-! The larger weight bounds of Lemma 5 for the physical displacement chart.
Independent surviving sets are allowed. The pin formulation is at the end. -/
namespace Primrose.Sharp.Quant
open Finset Balance Slack Ten

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V] {a : I → V} {S : I → Finset V} {R : I → V → V → Prop}
  {X : Finset I} {Y Z : Finset V} {n η r u : ℕ} {base full : Table I V}

/-- A surviving allowed nonneutral triple before restriction to the three
vertex sets. maxDegree applies that restriction in each physical part. -/
def extra (a : I → V) (S : I → Finset V) (R : I → V → V → Prop) (i : I) (j k : V) : Prop :=
  member a S i j k ∧ ¬ R i j k ∧ k ≠ a i + j

omit [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] in
theorem extra_iff (i : I) (j k : V) :
    extra a S R i j k ↔ offset a i j k ∈ S i ∧ ¬ R i j k ∧ offset a i j k ≠ 0 := by
  have h : offset a i j k = 0 ↔ k = a i + j := by
    rw [offset, sub_eq_zero, sub_eq_iff_eq_add]
  simp only [extra, member, Ne, h]

omit [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] in
theorem partition (h0 : ∀ i, 0 ∈ S i) (i : I) (j k : V) :
    (member a S i j k ∧ ¬ R i j k) ↔ live a R i j k ∨ extra a S R i j k := by
  constructor
  · rintro ⟨h, hr⟩
    by_cases he : k = a i + j
    · exact .inl ⟨he, hr⟩
    · exact .inr ⟨h, hr, he⟩
  · rintro (⟨e,hr⟩ | ⟨h,hr,_⟩)
    · exact ⟨by rw [member, offset, e, add_sub_cancel_right, sub_self]; exact h0 i, hr⟩
    · exact ⟨h, hr⟩

/-- The two tables carry the sharper estimates of Pair. The fields below
also expose the manuscript's requested constants without arithmetic casts
or any choice of a degree parameter by the caller. -/
structure Certificate (a : I → V) (S : I → Finset V) (R : I → V → V → Prop)
    (X : Finset I) (Y Z : Finset V) (n η : ℕ) (base full : Table I V) : Prop where
  pair : Pair (live a R) (extra a S R) X Y Z n η base full
  positive : 0 < lambdaSharp n η
  comparison : lambdaSharp n η < direct n η
  formula : ∃ q, Balanced X Y Z q ∧
    Margins X Y Z (pay (live a R) q) (deficit (live a R) X Y Z n) ∧
    (∀ x, |q x| ≤ (η:ℚ)/gap n η) ∧
    ∀ i j k, live a R i j k → base i j k = (1 + pay (live a R) q i j k)/n
  signedLift : ∀ (t : vec I V) (B : ℚ), Balanced X Y Z t → (∀ x, |t x| ≤ B) →
    ∃ q, Balanced X Y Z q ∧ Margins X Y Z (pay (live a R) q) t ∧
      ∀ x, |q x| ≤ 5*B/(3*gap n η)
  neutral : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, live a R i j k →
    lambdaSharp n η ≤ base i j k ∧
    |full i j k - base i j k| ≤ lambdaSharp n η / 2 ∧
    lambdaSharp n η / 2 ≤ full i j k
  nonneutral : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, extra a S R i j k →
    0 < full i j k ∧ full i j k = epsilonSharp n η (maxDegree X Y Z (extra a S R))
  support : ∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z,
    (member a S i j k ∧ ¬R i j k → 0 < full i j k) ∧
    (¬ (member a S i j k ∧ ¬R i j k) → full i j k = 0)

theorem certificate {l v p : vec I V} (h0 : ∀ i, 0 ∈ S i) (hη : 1 ≤ η) (hn : 8*η < n)
    (hx : X.card = n) (hy : Y.card = n) (hz : Z.card = n)
    (ctrl : Control (live a R) X Y Z n l v) (err : ErrorBound (live a R) X Y Z n η)
    (one : Response (live a R) X Y Z n p (fun _ => 1))
    (w : Pair (live a R) (extra a S R) X Y Z n η (pay (live a R) p) full) :
    Certificate a S R X Y Z n η (pay (live a R) p) full := by
  refine ⟨w, lambda_pos hn, lambda_lt_direct hη hn, one.deficit_lift err hx hy hz hn,
    fun _ _ ht hb => signed_lift ctrl err hy hz hη hn ht hb, ?_, ?_, ?_⟩
  · exact fun _ hi _ hj _ hk h => w.paper hη hn hi hj hk h
  · exact fun i hi j hj k hk h => ⟨w.extra_pos hn hi hj hk h, w.extra i hi j hj k hk h⟩
  · intro i hi j hj k hk
    rw [partition h0]
    constructor
    · rintro (h | h)
      · exact (half_pos (lambda_pos hn)).trans_le (w.paper hη hn hi hj hk h).2.2
      · exact w.extra_pos hn hi hj hk h
    · exact fun h => w.offFull i hi j hj k hk (fun he => h (.inl he)) (fun he => h (.inr he))

/-- The stronger-density hypothesis already implies the ordinary size
condition. No compatibility of X, Y, Z with a pin history is needed here. -/
theorem survivors (h0 : ∀ i, 0 ∈ S i) (e : I ≃ V) (b : I)
    (ha : ∀ i, i ≠ b → a i = e i) (hu : Damage.budget R u)
    (hx : X.card = n) (hy : Y.card = n) (hz : Z.card = n)
    (hm : Fintype.card V = n + r) (hn : 8*(r+u+1) < n) :
    ∃ base full, Certificate a S R X Y Z n (r+u+1) base full := by
  have inj : ∀ i ∉ ({b} : Finset I), ∀ j ∉ ({b} : Finset I), a i = a j → i = j := by
    intro i hi j hj eq
    rw [ha i (by simpa using hi), ha j (by simpa using hj)] at eq
    exact e.injective eq
  have dens : Enough n (r+u) r true := Or.inl (by omega)
  have ctrl := controlled hx hy hz hm (by simp) (by simp) inj hu dens
  have err := error_bound hx hy hz hm (by simp) inj hu
  obtain ⟨p, w', one, hw⟩ := weights (K := extra a S R) ctrl err hx hy hz (by omega) hn
    (fun _ _ _ h hk => hk.2.2 h.1)
  exact ⟨pay (live a R) p, w', certificate h0 (by omega) hn hx hy hz ctrl err one hw⟩

variable {T : Finset I} {y z : I → V}

theorem Certificate.full_positive
    (h : Certificate a S R (univ \ T) (univ \ T.image y) (univ \ T.image z) n η base full) :
    Damage.positive a S T y z R :=
  ⟨full, h.support, h.pair.fullUnit.rows, h.pair.fullUnit.cols, h.pair.fullUnit.symbols⟩

theorem Certificate.neutral_positive
    (h : Certificate a S R (univ \ T) (univ \ T.image y) (univ \ T.image z) n η base full) :
    Damage.positive a (fun _ => {0}) T y z R := by
  refine ⟨base, ?_, h.pair.neutralUnit.rows, h.pair.neutralUnit.cols, h.pair.neutralUnit.symbols⟩
  intro i hi j hj k hk
  have eq : member a (fun _ => {0}) i j k ↔ k = a i + j := by
    rw [member, mem_singleton, offset, sub_eq_zero, sub_eq_iff_eq_add]
  rw [eq]
  exact ⟨fun he => h.positive.trans_le (h.neutral i hi j hj k hk he).1,
    h.pair.offNeutral i hi j hj k hk⟩

end Primrose.Sharp.Quant

namespace Primrose.Sharp
open Finset Ten

/-- Stronger-density supplement to Lemma 5, with arbitrary deletion budget u
and exactly the surviving physical vertices from the legal history. -/
theorem lemma5_stronger_density {I V : Type} [Fintype I] [Fintype V] [DecidableEq I]
    [DecidableEq V] [AddCommGroup V] {a : I → V} {S : I → Finset V}
    {T : Finset I} {y z : I → V} {R : I → V → V → Prop} {u : ℕ}
    (h0 : ∀ i, 0 ∈ S i) (e : I ≃ V) (b : I) (ha : ∀ i, i ≠ b → a i = e i)
    (hleg : legal a S T y z) (hu : Damage.budget R u)
    (hd : 8*(T.card+u+1) < Fintype.card V - T.card) :
    ∃ base full, Quant.Certificate a S R (univ \ T) (univ \ T.image y) (univ \ T.image z)
      (Fintype.card V - T.card) (T.card+u+1) base full := by
  apply Quant.survivors h0 e b ha hu _ _ _ _ hd
  · rw [card_univ_sdiff, Fintype.card_congr e]
  · rw [card_univ_sdiff, card_image_of_injOn hleg.1]
  · rw [card_univ_sdiff, card_image_of_injOn hleg.2.1]
  · omega

end Primrose.Sharp
