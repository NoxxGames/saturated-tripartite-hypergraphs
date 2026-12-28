module

public import QuartetTotals

@[expose] public section

/-! Bare physical histories in the original row order. Offset-choice tags
are existentially quantified here, and proved uniquely recoverable. -/
namespace Primrose.Pruning.QuartetLift
open Finset Quartet Strategic

abbrev Assignment := (Fin 4 → Word) × (Fin 4 → Word)
abbrev Filter4 := Fin 4 → Fin 4 → Fin 4 → Fin 4 → Prop

def Allowed (u v w : ℕ) (P : Filter4) (p : Assignment) : Prop :=
  ∃ i j k l, P i j k l ∧ realization (actual u v w i j k l) p

abbrev Bare (u v w : ℕ) := {p // Allowed u v w (fun _ _ _ _ => True) p}
abbrev Passing (u v w : ℕ) := {p // Allowed u v w (fun i j k l => same i j k l = true) p}

lemma choices_inj (b s : ℕ) (hs : s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 8)
    (i j : Fin 4) (h : bits (value b s i) = bits (value b s j)) : i = j := by
  have e (k : Fin 4) : bits (value b s k) = bits b + bits (value 0 s k) := by
    rw [value,value,Nat.zero_xor,xor_bits]
  rw [e i,e j,add_right_inj] at h
  have lt (k : Fin 4) := value_lt (b:=0) (s:=s) (by decide) (by omega) k
  have hh := (same_bits (lt i) (lt j)).mp h
  have ht : ∀ a b : Fin 4, value 0 s a = value 0 s b → a=b := by
    rcases hs with rfl|rfl|rfl|rfl <;> decide
  exact ht i j hh

lemma recover {u v w : ℕ} {i j k l i' j' k' l' : Fin 4} {p : Assignment}
    (h : realization (actual u v w i j k l) p) (h' : realization (actual u v w i' j' k' l') p) :
    i=i' ∧ j=j' ∧ k=k' ∧ l=l' := by
  have e (a : Fin 4) := (h.2.2 a).symm.trans (h'.2.2 a)
  exact ⟨choices_inj 16 1 (by decide) _ _ (e 0),choices_inj u 2 (by decide) _ _ (e 1),
    choices_inj v 4 (by decide) _ _ (e 2),choices_inj w 8 (by decide) _ _ (e 3)⟩

abbrev Tagged (u v w : ℕ) (P : Filter4) :=
  (i : Fin 4) × (j : Fin 4) × (k : Fin 4) × (l : Fin 4) ×
    {p // P i j k l ∧ realization (actual u v w i j k l) p}

lemma erase_tags (u v w : ℕ) (P : Filter4) :
    Nat.card {p // Allowed u v w P p} = Nat.card (Tagged u v w P) := by
  let f : Tagged u v w P → {p // Allowed u v w P p} :=
    fun ⟨i,j,k,l,p,h⟩ => ⟨p,i,j,k,l,h⟩
  have hi : Function.Injective f := by
    rintro ⟨i,j,k,l,p,h⟩ ⟨i',j',k',l',p',h'⟩ he
    have hh : p = p' := congrArg Subtype.val he
    subst p'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := recover h.2 h'.2
    rfl
  have ho : Function.Surjective f := by
    rintro ⟨p,i,j,k,l,h⟩
    exact ⟨⟨i,j,k,l,p,h⟩,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi,ho⟩).symm

lemma bare_card (u v w : ℕ) : Nat.card (Bare u v w) = Nat.card (Completed u v w) := by
  unfold Bare
  rw [erase_tags]
  simp only [Tagged,true_and,Completed]

lemma pass_card (u v w : ℕ) : Nat.card (Passing u v w) = Nat.card (Selected u v w true) :=
  erase_tags u v w (fun i j k l => same i j k l = true)

/-- The two completed-history counts with no offset tags and no enumeration
of the 64^4 candidate columns per offset word. Passing means same mode as
in the existing QuartetControl cells. -/
theorem completed_counts :
    (Nat.card (Passing 6 9 47) = 442851328 ∧ Nat.card (Bare 6 9 47) = 3542810624) ∧
    (Nat.card (Passing 1 2 3) = 442854400 ∧ Nat.card (Bare 1 2 3) = 3549948928) := by
  simp only [pass_card,bare_card]
  exact ⟨first_totals,second_totals⟩

noncomputable def fraction (u v w : ℕ) : ℚ :=
  Nat.card (Passing u v w) / (Nat.card (Bare u v w) : ℚ)

theorem completed_rates :
    fraction 6 9 47 = 1/8 ∧ fraction 1 2 3 = 432475/3466747 ∧ fraction 1 2 3 ≠ 1/8 := by
  simp only [fraction,pass_card,bare_card]
  exact rates

/-- Binary vector spaces. No restriction on the fourth label. -/
theorem vector_formula {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [DecidableEq V] {a b c : V} (hs : Distinct a b c) (d : V) (hm : 6 ≤ Fintype.card V) :
    Nat.card {p // realization (vec a b c d) p} =
      fourCount (Fintype.card V) (category a b c d) := by
  have h : Binary V := by
    intro x
    rw [← two_smul (ZMod 2) x,show (2:ZMod 2) = 0 by decide,zero_smul]
  rw [realization_card,count_four h hs d hm]

/-- Subtract only after adding the correction. This version has no side
bound, apart from the distinctness of the first three displacements. -/
theorem all_orders {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (h : Binary V) {a b c : V} (hs : Distinct a b c) (d : V) :
    Nat.card {p // realization (vec a b c d) p} =
      Fintype.card V * threeCount (Fintype.card V) +
        correction (Fintype.card V) (category a b c d) - 6*threeCount (Fintype.card V) := by
  rw [realization_card,← general_identity h hs d,Nat.add_sub_cancel]

theorem order_four {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (h : Binary V) {a b c : V} (hs : Distinct a b c) (d : V)
    (hm : Fintype.card V = 4) :
    Nat.card {p // realization (vec a b c d) p} =
      (if a=d ∨ b=d ∨ c=d then 0 else 8) := by
  rw [all_orders h hs,hm,category]
  split
  · decide
  next hd =>
    obtain ⟨ha,hb,hc⟩ := (show a ≠ d ∧ b ≠ d ∧ c ≠ d by grind)
    obtain ⟨ab,ac,bc⟩ := hs
    have eq : ({a,b,c,d} : Finset V) = univ := by
      apply eq_univ_of_card
      simp [hm,ha,hb,hc,ab,ac,bc]
    have hx : a+b+c ∈ ({a,b,c,d} : Finset V) := by rw [eq]; exact mem_univ _
    have ht (x y z : V) (ne : y ≠ z) : x+y+z ≠ x := by
      intro he
      rw [add_assoc] at he
      have hz : y+z = 0 := add_left_cancel (he.trans (add_zero x).symm)
      exact ne ((eq_neg_of_add_eq_zero_left hz).trans (neg_self h _))
    have hn : a+b+c ≠ b := by rw [add_comm a b]; exact ht b a c ac
    have hn' : a+b+c ≠ c := by rw [add_comm (a+b) c,← add_assoc]; exact ht c a b ab
    simp only [mem_insert,mem_singleton,ht a b c bc,hn,hn',false_or] at hx
    rw [hx,h,ite_eq_left rfl]
    decide






end Primrose.Pruning.QuartetLift
