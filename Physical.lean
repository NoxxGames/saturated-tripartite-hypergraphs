module

public import Board
public import Lower

@[expose] public section

/-! Page 1's recursion implies the necessary row game, with actual legal
    prefixes. These are distinct from offsets chosen in the original lists. -/
namespace Primrose
open Finset Module Ten
variable {I V : Type} [DecidableEq I] [AddCommGroup V] [DecidableEq V]
variable {a : I → V} {S : I → Finset V} {T : Finset I} {y z : I → V}
variable {i : I} {j k : V}

theorem legal_step (hl : legal a S T y z) (hi : i ∉ T) (hj : j ∉ T.image y)
    (hk : k ∉ T.image z) (he : member a S i j k) :
    legal a S (insert i T) (Function.update y i j) (Function.update z i k) := by
  refine ⟨Displacement.extend _ _ _ hl.1 (fun b hb e => hj (mem_image.mpr ⟨b,hb,e⟩)),
    Displacement.extend _ _ _ hl.2.1 (fun b hb e => hk (mem_image.mpr ⟨b,hb,e⟩)),?_⟩
  intro r hr
  rcases mem_insert.mp hr with e|h
  · subst r
    rw [Function.update_self,Function.update_self]
    exact he
  have ne : r ≠ i := by rintro rfl; exact hi h
  rw [Function.update_of_ne ne,Function.update_of_ne ne]
  exact hl.2.2 r h

variable [Fintype I] [Fintype V]

/-- Even with a nonempty physical prefix the charge can be updated additively. -/
def charge (a : I → V) (T : Finset I) (y z : I → V) :=
  target a - ∑ r ∈ T, offset a r (y r) (z r)

omit [Fintype V] [DecidableEq V] in
theorem charge_step (hi : i ∉ T) (j k : V) :
    charge a (insert i T) (Function.update y i j) (Function.update z i k) =
      charge a T y z - offset a i j k := by
  unfold charge
  rw [sum_insert hi, Function.update_self,Function.update_self]
  have he : ∑ r ∈ T, offset a r (Function.update y i j r) (Function.update z i k r)
      = ∑ r ∈ T, offset a r (y r) (z r) := by
    refine sum_congr rfl ?_
    intro r hr
    have hn : r ≠ i := by rintro rfl; exact hi hr
    rw [Function.update_of_ne hn,Function.update_of_ne hn]
  rw [he]
  abel

variable [Module (ZMod 2) V]

theorem row_game {n : ℕ} (hl : legal a S T y z) (bound : T.card + n ≤ Fintype.card I)
    (ht : test a S n T y z) : can S n (univ \ T) (charge a T y z) := by
  induction n generalizing T y z with
  | zero =>
    rw [test] at ht
    rw [can]
    exact generated_le_space S _ (signed_charge hl ht.1)
  | succ n ih =>
    rw [test] at ht
    have replies : ∀ i ∈ univ \ T, ∃ u ∈ S i,
        can S n ((univ \ T).erase i) (charge a T y z - u) := by
      intro r hr
      have hn := (mem_sdiff.mp hr).2
      obtain ⟨b,c,_,hb,hc,ha,ht'⟩ := ht.1 r hn
      refine ⟨offset a r b c,ha,?_⟩
      have h := ih (legal_step hl hn hb hc ha)
        (by rw [card_insert_of_notMem hn]; omega) ht'
      rw [charge_step hn] at h
      have e : univ \ insert r T = (univ \ T).erase r := by
        ext v
        simp
      rwa [e] at h
    rw [can]
    refine ⟨?_,replies⟩
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (univ \ T).card by rw [card_univ_sdiff];omega)
    obtain ⟨u,hu,hs⟩ := replies r hr
    have h1 := Pivot.mono (erase_subset r (univ \ T)) (Pivot.can_charge hs)
    have h2 := (space S (univ \ T)).add_mem h1 (Pivot.enter hr hu)
    rwa [sub_add_cancel] at h2

omit [DecidableEq I] [DecidableEq V] in
theorem enough_rows (m : Fintype.card I = Fintype.card V) :
    finrank (ZMod 2) V ≤ Fintype.card I := by
  rw [m,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
  exact Nat.lt_two_pow_self.le

theorem can_of_accepts {n : ℕ} (h : n ≤ Fintype.card I) (ht : accepts a S n) :
    can S n univ (target a) := by
  have hl : legal a S ∅ (fun _ => 0) (fun _ => 0) := by simp [legal]
  have g := row_game hl (n:=n) (by simpa using h) ht
  simpa [charge] using g

/-- The first claim in Theorem 2 for nonempty normalized allowances. -/
theorem rejection (m : Fintype.card I = Fintype.card V) (hz : ∀ i, 0 ∈ S i)
    (hno : ¬ ∃ y z : I ≃ V, ∀ i, member a S i (y i) (z i)) :
    ¬ accepts a S (finrank (ZMod 2) V - 1) :=
  fun h => not_can_of_not_reach (fun i _ => hz i) (Displacement.no_sum m hno)
    (can_of_accepts ((Nat.sub_le _ 1).trans (enough_rows m)) h)

/-- Lemma 8 on the actual board. Only the two row pivots after the same
    prefix are needed. No conclusion about extending a chosen partial matching. -/
theorem lemma8_physical (m : Fintype.card I = Fintype.card V) (hz : ∀ i, 0 ∈ S i)
    (hs : physicalSaturated a S) (ht : accepts a S (finrank (ZMod 2) V - 2))
    {j : I} (hi : i ∈ special S univ) (hj : j ∈ special S univ) (ne : i ≠ j) :
    ∃ x : V, x ≠ 0 ∧ x ∈ lin (S i) ∧ x ∈ lin (S j) :=
  lemma8_rows (fun i _ => hz i) (Displacement.no_sum m hs.1)
    (can_of_accepts ((Nat.sub_le _ 2).trans (enough_rows m)) ht) hi hj ne

/-- Manuscript Lemma 9. In fact, the argument needs no lower bound on d. -/
theorem lemma9 (m : Fintype.card I = Fintype.card V) (hz : ∀ i, 0 ∈ S i)
    (hs : physicalSaturated a S) (ht : accepts a S (finrank (ZMod 2) V - 2))
    {j : I} (hi : i ∈ special S univ) (hj : j ∈ special S univ) (ne : i ≠ j)
    (h3 : (S i).card = 3) : 5 ≤ (S j).card :=
  lemma9_algebraic (fun i _ => hz i) ((Displacement.actual_saturation m).mp hs)
    (can_of_accepts ((Nat.sub_le _ 2).trans (enough_rows m)) ht) hi hj ne h3

theorem strategic_physical_lower (m : Fintype.card I = Fintype.card V) (hz : ∀ i, 0 ∈ S i)
    (hd : 2 ≤ finrank (ZMod 2) V) (hs : physicalSaturated a S)
    (ht : accepts a S (finrank (ZMod 2) V - 2)) :
    Fintype.card V * (Fintype.card V + strategicExcess (finrank (ZMod 2) V)) ≤
      (edges a S).card := by
  have h := strategic_lower (fun i _ => hz i) ((Displacement.actual_saturation m).mp hs)
    (can_of_accepts ((Nat.sub_le _ 2).trans (enough_rows m)) ht) hd
  rw [card_univ,m] at h
  rw [edges_card]
  exact Nat.mul_le_mul_left _ h

theorem universal_physical_lower (m : Fintype.card I = Fintype.card V) (hz : ∀ i, 0 ∈ S i)
    (hs : physicalSaturated a S) (hh : ∀ n ≤ finrank (ZMod 2) V - 2, allSigned a S n) :
    Fintype.card V * (Fintype.card V + finrank (ZMod 2) V * (finrank (ZMod 2) V - 1))
      ≤ (edges a S).card := by
  have hplan : Pivot.plans S (finrank (ZMod 2) V - 2) univ (target a) := by
    intro t _ h
    have hc := binary_charge_all hh _ (subset_univ _) h (fun _ => 0) (fun i _ => hz i)
    have ht : (univ : Finset I) \ (univ \ t) = t := by ext; simp
    rw [ht] at hc
    exact ⟨_,⟨fun _ => 0,fun i _ => hz i,rfl⟩,hc⟩
  exact lemma10_binary_physical_count rfl rfl m
    (special_card_of_plans (fun i _ => hz i) (Displacement.no_sum m hs.1) hplan) hz hs hh
end Primrose
