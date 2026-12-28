module

public import StrategyFlags

@[expose] public section

/-!
# Independent uniform-offset sampling for the actual strategic family

T fixes the named rows before sampling. Every other row receives dummy
value zero to encode each tuple exactly once. Singleton forced rows cost
no bits. We count offsets, not completed physical histories.
-/

namespace Primrose.Strategic.Frame
open Finset Ten Module

variable {I V : Type} [DecidableEq I] [Fintype I] [AddCommGroup V] [Module (ZMod 2) V]
    [DecidableEq V] (F : Frame I V)

def tuples (T : Finset I) (S : I → Finset V) : Finset (I → V) :=
  Fintype.piFinset (fun i => if i ∈ T then S i else {0})

omit [Module (ZMod 2) V] [DecidableEq V] in
lemma in_tuples (T : Finset I) (S : I → Finset V) (f : I → V) :
    f ∈ tuples T S ↔ (∀ i ∈ T, f i ∈ S i) ∧ (∀ i ∉ T, f i=0) := by
  rw [tuples,Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [hi] using h i,fun i hi => by simpa [hi] using h i⟩
  · rintro ⟨g,h⟩ i
    by_cases hi : i ∈ T
    · simpa [hi] using g i hi
    · simp [hi,h i hi]

omit [DecidableEq V] in
lemma count_tuples (T : Finset I) (S : I → Finset V) (n : ℕ)
    (inside : ∀ i ∈ F.rows,(S i).card=n)
    (outside : ∀ i ∉ F.rows,(S i).card=1) :
    (tuples T S).card=n^(T ∩ F.rows).card := by
  rw [tuples, Fintype.card_piFinset]
  have h : ∀ i ∈ (univ : Finset I), (if i ∈ T then S i else {0}).card =
      (if i ∈ T ∩ F.rows then n else 1) := by
    intro i _
    by_cases ht : i ∈ T
    · by_cases hr : i ∈ F.rows
      · simp [ht,hr,inside _ hr]
      · simp [ht,hr,outside _ hr]
    · simp [ht]
  rw [prod_congr rfl h,prod_ite_mem,univ_inter,prod_const]

noncomputable def good (T : Finset I) : Finset (I → V) := by
  classical
  exact (tuples T F.allow).filter fun f =>
    F.goal - ∑ i ∈ T,f i ∈ generated F.allow (univ \ T)

lemma in_good (T : Finset I) (f : I → V) :
    f ∈ F.good T ↔ f ∈ tuples T F.allow ∧
      F.goal - ∑ i ∈ T,f i ∈ generated F.allow (univ \ T) := by
  classical
  exact mem_filter

lemma good_mode {T : Finset I} (ht : T.card < F.rows.card) :
    F.good T = tuples T F.off ∪ tuples T F.on := by
  ext f
  rw [F.in_good,mem_union,in_tuples,in_tuples,in_tuples]
  constructor
  · rintro ⟨⟨g,h⟩,gen⟩
    rcases (F.uniform_iff ht g).mp gen with ho|ho
    · exact Or.inl ⟨ho,h⟩
    · exact Or.inr ⟨ho,h⟩
  · rintro (⟨ho,h⟩|⟨ho,h⟩)
    · exact ⟨⟨fun i hi => by rw [F.both];exact mem_union_left _ (ho i hi),h⟩,
        F.uniform_good ht (Or.inl ho)⟩
    · exact ⟨⟨fun i hi => by rw [F.both];exact mem_union_right _ (ho i hi),h⟩,
        F.uniform_good ht (Or.inr ho)⟩

theorem counts {T : Finset I} (ht : T.card < F.rows.card)
    (hp : (T ∩ F.rows).Nonempty) :
    (tuples T F.allow).card = 4^(T ∩ F.rows).card ∧
    (F.good T).card = 2*2^(T ∩ F.rows).card := by
  constructor
  · exact F.count_tuples _ _ _ (fun _ hi => F.size hi)
      (fun i h => by simp [allow,h])
  · have dis : Disjoint (tuples T F.off) (tuples T F.on) := by
      obtain ⟨i,hi⟩ := hp
      obtain ⟨ht,hr⟩ := mem_inter.mp hi
      apply disjoint_left.mpr
      intro f h g
      exact disjoint_left.mp (F.separated hr) (((in_tuples ..).mp h).1 i ht)
        (((in_tuples ..).mp g).1 i ht)
    rw [F.good_mode ht,card_union_of_disjoint dis,
      F.count_tuples T F.off 2 (fun _ hi => F.off_size hi) (fun i h => by simp [off,h]),
      F.count_tuples T F.on 2 (fun _ hi => F.on_size hi) (fun i h => by simp [on,h]),
      two_mul]

/-- An integral identity for the exact fraction 1 / 2^(ℓ−1). -/
theorem fraction {T : Finset I} (ht : T.card < F.rows.card)
    (hp : (T ∩ F.rows).Nonempty) :
    (F.good T).card * 2^((T ∩ F.rows).card-1) = (tuples T F.allow).card := by
  obtain ⟨all,good⟩ := F.counts ht hp
  let l := (T ∩ F.rows).card
  have hl : 1 ≤ l := card_pos.mpr hp
  rw [all,good]
  change 2*2^l*2^(l-1) = 4^l
  rw [mul_comm 2 (2^l), mul_assoc,← pow_succ',Nat.sub_add_cancel hl]
  exact (mul_pow 2 2 l).symm

variable [Fintype V]
variable {A : I → V} {T : Finset I} {y z : I → V}

omit [Fintype I] [DecidableEq I] [DecidableEq V] in
lemma room (ht : T.card < F.rows.card) : 4*T.card+3 ≤ Fintype.card V := by
  have bound := F.count
  have large := F.many
  rw [Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card]
  have := binary_room (finrank (ZMod 2) V) (by omega)
  omega

/-- Under a one-entry placement every tuple is realized and its signed
status is the same on *all* original-name realizations. -/
theorem physical (e : I ≃ V) (b : I) (ha : ∀ i,i≠b → A i=e i)
    (target_ok : Ten.target A = F.goal) (ht : T.card < F.rows.card)
    (f : I → V) (hf : f ∈ tuples T F.allow) :
    (∃ y z, Ten.legal A F.allow T y z ∧
      ∀ i ∈ T, offset A i (y i) (z i) = f i) ∧
    (∀ y z, Ten.legal A F.allow T y z → (∀ i ∈ T, offset A i (y i) (z i) = f i) →
      (Ten.signed A F.allow T y z ↔ F.sameMode T f)) := by
  have ok := ((in_tuples ..).mp hf).1
  have hs := F.room ht
  constructor
  · obtain ⟨y,z,hy,hz,h⟩ := Ten.realize_offsets A f T (by omega)
    exact ⟨y,z,⟨hy,hz,fun i hi => by rw [h i hi];exact ok i hi⟩,h⟩
  intro y z hl he
  rw [Ten.signed_iff_charge e b ha F.zero_allow hl hs,target_ok,sum_congr rfl he]
  exact F.uniform_iff ht ok

/-- Every physical offset tuple has the claimed acceptance status, so one
can count the actual tuple set by its signed extensions. -/
theorem physical_set (e : I ≃ V) (b : I) (ha : ∀ i,i≠b → A i=e i)
    (target_ok : Ten.target A = F.goal) (ht : T.card < F.rows.card) (f : I → V) :
    f ∈ F.good T ↔
      f ∈ tuples T F.allow ∧ ∃ y z, Ten.legal A F.allow T y z ∧ Ten.signed A F.allow T y z ∧
        ∀ i ∈ T, offset A i (y i) (z i) = f i := by
  constructor
  · intro h
    obtain ⟨hf,g⟩ := (F.in_good T f).mp h
    obtain ⟨⟨y,z,hl,hr⟩,teste⟩ := F.physical e b ha target_ok ht f hf
    have modes := (F.uniform_iff ht ((in_tuples ..).mp hf).1).mp g
    exact ⟨hf,y,z,hl,(teste y z hl hr).mpr modes,hr⟩
  · rintro ⟨hf,y,z,hl,hw,hr⟩
    rw [F.in_good]
    refine ⟨hf,?_⟩
    have h := Ten.signed_charge hl hw
    rwa [target_ok,sum_congr rfl hr] at h

end Primrose.Strategic.Frame
