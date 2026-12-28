module

public import Raw
public import Attainment
public import AllHistory
public import Baseline
public import Fractional
public import Response

@[expose] public section

/-!
# Theorem 2 of Sparse tripartite hypergraphs saturated for perfect matchings, v10

One row per vertex of I. Both other parts have labels in V. There is no
normalisation or nonemptiness assumption on rows in the extremal domains.
The minima are taken over *all* saturated NO systems with the indicated
acceptance condition. Complete shadows and strict rational feasibility are
additional conclusions on the attaining systems, not extra hypotheses.
-/
namespace Primrose
open Finset Module Ten

def strategicCount (d m : ℕ) : ℕ :=
  if d = 2 then 24 else m * (m + 3 * (d-1))

def universalCount (d m : ℕ) : ℕ := m * (m + d * (d-1))

variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V]
  [Fintype V] [DecidableEq V]

def noPerfect (a : I → V) (S : I → Finset V) : Prop :=
  ¬ ∃ y z : I ≃ V, ∀ i, member a S i (y i) (z i)

def firstRejects (a : I → V) (S : I → Finset V) (n : ℕ) : Prop :=
  (∀ k < n, accepts a S k) ∧ ¬accepts a S n

def everySigned (a : I → V) (S : I → Finset V) (n : ℕ) : Prop :=
  ∀ k ≤ n, allSigned a S k

/-- Both extremizers have all three pair shadows, actual rejection at
    exactly d-1 and simultaneous strict positivity after every short history. -/
def extremizer (a : I → V) (S : I → Finset V) (d M : ℕ) : Prop :=
  physicalSaturated a S ∧ (edges a S).card = M ∧ completePairs a S ∧
  firstRejects a S (d-1) ∧ positiveThrough a S (d-2)

def strategicSpectrum (I V : Type) [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Fintype V] [DecidableEq V] (d : ℕ) : Set ℕ :=
  {N | ∃ (a : I → V) (S : I → Finset V), physicalSaturated a S ∧
    accepts a S (d-2) ∧ (edges a S).card = N}

def universalSpectrum (I V : Type) [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Fintype V] [DecidableEq V] (d : ℕ) : Set ℕ :=
  {N | ∃ (a : I → V) (S : I → Finset V), physicalSaturated a S ∧
    everySigned a S (d-2) ∧ (edges a S).card = N}

def depths (I V : Type) [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Fintype V] [DecidableEq V] : Set ℕ :=
  {n | ∃ (a : I → V) (S : I → Finset V), noPerfect a S ∧ firstRejects a S n}

structure TheoremTwo (I V : Type) [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Fintype V] [DecidableEq V] (d m : ℕ) : Prop where
  rowSize : Fintype.card I = m
  side : Fintype.card V = m
  power : m = 2 ^ d
  rejectionBound : ∀ (a : I → V) (S : I → Finset V), noPerfect a S → ¬ accepts a S (d-1)
  strategicMin : IsLeast (strategicSpectrum I V d) (strategicCount d m)
  universalMin : IsLeast (universalSpectrum I V d) (universalCount d m)
  strategicWitness : ∃ (a : I → V) (S : I → Finset V),
    extremizer a S d (strategicCount d m) ∧ accepts a S (d-2)
  universalWitness : ∃ (a : I → V) (S : I → Finset V),
    extremizer a S d (universalCount d m) ∧ everySigned a S (d-2)
  maxDepth : IsGreatest (depths I V) (d-1)

theorem binary_room (d : ℕ) (hd : 2 ≤ d) : 4 * (d-2) + 4 ≤ 2^d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k with
  | zero => decide
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.pow_succ]
    omega

variable [Module (ZMod 2) V]

theorem from_lists {S : I → Finset V} {L : V} {eCount d : ℕ}
    (card : Fintype.card I = Fintype.card V) (dim : finrank (ZMod 2) V = d) (hd : 2 ≤ d)
    (hz : ∀ i, 0 ∈ S i) (sat : saturated S univ L)
    (hcnt : ∑ i, (S i).card = Fintype.card I + eCount)
    (hu : ∃ i, ∃ u ∈ S i, u ≠ (0:V) ∧ u ≠ L)
    (stable : ∀ T : Finset I, T.card ≤ d - 2 → L ∈ space S (univ \ T)) :
    ∃ a : I → V, extremizer a S d (Fintype.card V * (Fintype.card V + eCount)) ∧
      accepts a S (d-2) ∧
      ((∀ T : Finset I, T.card ≤ d - 2 → space S (univ \ T) = ⊤) → everySigned a S (d-2)) := by
  obtain ⟨a,e,b,ha,hl,hpair⟩ := baseline card (by omega) hz hu
  have size : 4 * (d-2)+4 ≤ Fintype.card V := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,dim]
    exact binary_room d hd
  have ps : physicalSaturated a S := (Displacement.actual_saturation card).mpr (by rwa [hl])
  have pos := positive_through_replacement e b ha hz (d-2) size
  have p : ∀ k ≤ d-2, accepts a S k := by
    intro k hk
    apply accepts_of_neutral e b ha hz k (by omega)
    · intro T hT
      rw [hl]
      exact stable T (by omega)
    · exact fun T ht => pos T (ht.trans hk)
  have reject := raw_rejection card (show 2 ≤ finrank (ZMod 2) V by omega)
    (a:=a) (S:=S) ps.1
  rw [dim] at reject
  refine ⟨a,⟨ps,?_,hpair,⟨fun k h => p k (by omega),reject⟩,pos⟩,p _ le_rfl,?_⟩
  · rw [edges_card,hcnt,card]
  exact signed_of_full e b ha hz _ size

/-- V may be any finite binary vector space, with arbitrary names on the first part. -/
theorem theorem2_general {d : ℕ} (hd : 2 ≤ d) (dim : finrank (ZMod 2) V = d)
    (card : Fintype.card I = Fintype.card V) : TheoremTwo I V d (2^d) := by
  subst d
  let D := finrank (ZMod 2) V
  let m := Fintype.card V
  have hm : m = 2^D := by
    unfold m D
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have eq : strategicCount D m = m * (m + strategicExcess D) := by
    unfold strategicCount strategicExcess
    by_cases h : D = 2
    · rw [ite_eq_left h,ite_eq_left h,hm,h];decide
    rw [ite_eq_right h,ite_eq_right h]
  have ew : ∃ (a : I → V) (S : I → Finset V), extremizer a S D (universalCount D m) ∧
      everySigned a S (D-2) := by
    obtain ⟨S,L,_,hz,sat,hcnt,hu,hall⟩ := allHistory_attainment card hd
    obtain ⟨a,ha,_,univS⟩ := from_lists card rfl hd hz sat hcnt hu (by
      intro t ht
      rw [hall t ht];trivial)
    refine ⟨a,S,?_,univS hall⟩
    unfold universalCount
    rw [Nat.mul_comm D (D-1)]
    exact ha
  have es : ∃ (a : I → V) (S : I → Finset V), extremizer a S D (strategicCount D m) ∧
      accepts a S (D-2) := by
    by_cases h : D = 2
    · obtain ⟨a,S,ha,_⟩ := ew
      have h' : strategicCount D m = universalCount D m := by
        rw [eq];unfold universalCount strategicExcess;rw [h];rfl
      exact ⟨a,S,h' ▸ ha,ha.2.2.2.1.1 _ (by omega)⟩
    obtain ⟨S,L,_,hz,sat,hcnt,hu,hstay⟩ := strategic_attainment card (by unfold D at h; omega)
    obtain ⟨a,ha,ok,_⟩ := from_lists card rfl hd hz sat hcnt hu hstay
    refine ⟨a,S,?_,ok⟩
    rw [eq,strategicExcess,ite_eq_right h,Nat.mul_comm 3 _]
    exact ha
  have no : ∀ (a : I → V) (S : I → Finset V), noPerfect a S → ¬accepts a S (D-1) :=
    fun _ _ h => raw_rejection card hd h
  change TheoremTwo I V D (2^D)
  rw [← hm]
  refine ⟨card,rfl,hm,no,?_,?_,es,ew,?_⟩
  · obtain ⟨a,S,hS,hp⟩ := es
    refine ⟨⟨a,S,hS.1,hp,hS.2.1⟩,?_⟩
    rintro _ ⟨b,T,hT,hpass,rfl⟩
    rw [eq]
    exact raw_strategic_physical_lower card hd hT hpass
  · obtain ⟨a,S,hS,hp⟩ := ew
    refine ⟨⟨a,S,hS.1,hp,hS.2.1⟩,?_⟩
    rintro _ ⟨b,T,hT,hpass,rfl⟩
    exact raw_universal_physical_lower card hT hpass
  obtain ⟨a,S,hS,_⟩ := es
  refine ⟨⟨a,S,hS.1.1,hS.2.2.2.1⟩,?_⟩
  rintro k ⟨b,T,hT,hfst⟩
  exact le_of_not_gt (fun hgt => no b T hT (hfst.1 _ hgt))

abbrev Binary (d : ℕ) := Fin d → ZMod 2
abbrev Rows (d : ℕ) := Fin (2^d)

/-- Theorem 2 in the paper's binary model. The only assumption is d ≥ 2. -/
theorem theorem2 (d : ℕ) (hd : 2 ≤ d) :
    TheoremTwo (Rows d) (Binary d) d (2^d) :=
  theorem2_general hd (by simp [Binary]) (by simp [Rows,Binary,ZMod.card])

end Primrose
