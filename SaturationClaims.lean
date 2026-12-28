module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.GroupTheory.Index
@[expose] public section

/-!
# Saturated tripartite hypergraphs, revision 11
The numbered claims of revision 11, the prescribed product layout
and two weight bounds. The existence theorems concern one witness at
each size and depth. Auxiliary computations have separate scope.
This statement file imports mathlib alone. The deliberate holes request proofs
from the separately compiled V11 solution. Each part has its own physical vertices.
-/
namespace Primrose
open Finset
/-! ## Displacements and the physical tests -/
namespace Ten
variable {I V : Type} [AddCommGroup V]
/-- Subtract the column label and the chosen baseline from the symbol. -/
def offset (a : I → V) (i : I) (y z : V) : V := z - y - a i
/-- A matching on the specified rows. The maps give distinct columns and distinct symbols there. -/
def legal (a : I → V) (S : I → Finset V) (T : Finset I) (y z : I → V) : Prop :=
  Set.InjOn y (T : Set I) ∧ Set.InjOn z (T : Set I) ∧
    ∀ i ∈ T, offset a i (y i) (z i) ∈ S i
/-- No old perfect matching. Adding just the named physical triple suffices. -/
def physicalSaturated (a : I → V) (S : I → Finset V) : Prop :=
  (¬ ∃ y z : I ≃ V, ∀ i, offset a i (y i) (z i) ∈ S i) ∧
  ∀ (i : I) (b c : V), offset a i b c ∉ S i →
    ∃ y z : I ≃ V, ∀ j, offset a j (y j) (z j) ∈ S j ∨ (j = i ∧ y j = b ∧ z j = c)
variable [Fintype I] [Fintype V]
/-- Every perfect matching of the whole chart must realise this sum of offsets. -/
def target (a : I → V) : V := -(∑ i, a i)
variable [DecidableEq I] [DecidableEq V]
/-- The actual residual equations. Extend the signed weights by zero at deleted
vertices and at triples outside the support. Every remaining margin is one. -/
def signed (a : I → V) (S : I → Finset V) (T : Finset I) (y z : I → V) : Prop :=
  ∃ w : I → V → V → ℤ,
    (∀ i b c, w i b c ≠ 0 →
      i ∉ T ∧ b ∉ T.image y ∧ c ∉ T.image z ∧ offset a i b c ∈ S i) ∧
    (∀ i, (∑ b, ∑ c, w i b c) = if i ∈ T then 0 else 1) ∧
    (∀ b, (∑ i, ∑ c, w i b c) = if b ∈ T.image y then 0 else 1) ∧
    (∀ c, (∑ i, ∑ b, w i b c) = if c ∈ T.image z then 0 else 1)
/-- Raw allowed triples in the supplied chart. -/
def edges (a : I → V) (S : I → Finset V) : Finset (I × V × V) :=
  univ.filter (fun p => offset a p.1 p.2.1 p.2.2 ∈ S p.1)
/-- Every legal matching of exactly k triples has a signed residual table. -/
def allSigned (a : I → V) (S : I → Finset V) (k : ℕ) : Prop :=
  ∀ T : Finset I, T.card = k → ∀ y z : I → V, legal a S T y z → signed a S T y z
end Ten
open Ten
section
/-- A perfect matching on the given finite sides, using only the relation E. -/
def bip {I J : Type} (X : Finset I) (Y : Finset J) (E : I → J → Prop) : Prop :=
  ∃ f : (↥X) ≃ (↥Y), ∀ i : ↥X, E i (f i)
variable {I V : Type} [AddCommGroup V] [DecidableEq V]
/-- All pairs realising an allowed offset in a row give present triples. -/
def member (a : I → V) (S : I → Finset V) (i : I) (j k : V) : Prop :=
  offset a i j k ∈ S i
/-- One nonnegative rational table with unit margins on the surviving box. Strict requires positivity on every present edge there. -/
def fractional (strict : Bool) (a : I → V) (S : I → Finset V)
    (X : Finset I) (Y Z : Finset V) : Prop :=
  ∃ w : I → V → V → ℚ,
    (∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z,
       0 ≤ w i j k ∧ (w i j k ≠ 0 → member a S i j k) ∧
       (strict = true → member a S i j k → 0 < w i j k)) ∧
    (∀ i ∈ X, (∑ j ∈ Y, ∑ k ∈ Z, w i j k) = 1) ∧
    (∀ j ∈ Y, (∑ i ∈ X, ∑ k ∈ Z, w i j k) = 1) ∧
    (∀ k ∈ Z, (∑ i ∈ X, ∑ j ∈ Y, w i j k) = 1)
/-- Perfect matchings in each of the three pair projections, with the third vertex also surviving. -/
def pairTests (a : I → V) (S : I → Finset V)
    (X : Finset I) (Y Z : Finset V) : Prop :=
    bip X Y (fun i j => ∃ k ∈ Z, member a S i j k) ∧
    bip X Z (fun i k => ∃ j ∈ Y, member a S i j k) ∧
    bip Y Z (fun j k => ∃ i ∈ X, member a S i j k)
variable [Fintype I] [Fintype V] [DecidableEq I]
/-- Independent signed and rational tables together with the three projected matchings. -/
def basic (a : I → V) (S : I → Finset V)
    (T : Finset I) (y z : I → V) : Prop :=
    signed a S T y z ∧
    fractional false a S (univ \ T) (univ \ T.image y) (univ \ T.image z) ∧
    pairTests a S (univ \ T) (univ \ T.image y) (univ \ T.image z)
/-- At each positive depth every vertex must have a reply leaving a passing residual. At depth zero use the basic test. -/
def test (a : I → V) (S : I → Finset V) :
    ℕ → Finset I → (I → V) → (I → V) → Prop
  | 0, T, y, z => basic a S T y z
  | n+1,T,y,z =>
    let reply := fun i j k => i ∉ T ∧ j ∉ T.image y ∧ k ∉ T.image z ∧
        member a S i j k ∧ test a S n (insert i T) (Function.update y i j) (Function.update z i k)
    (∀ i, i ∉ T → ∃ j k, reply i j k) ∧
    (∀ j, j ∉ T.image y → ∃ i k, reply i j k) ∧
    (∀ k, k ∉ T.image z → ∃ i j, reply i j k)
/-- The recursive test starting with no deletions. -/
def accepts (a : I → V) (S : I → Finset V) (k : ℕ) : Prop :=
    test a S k ∅ (fun _ => 0) (fun _ => 0)
/-- Every legal matching of at most the specified size leaves simultaneous strict fractional feasibility. -/
def positiveThrough (a : I → V) (S : I → Finset V) (k : ℕ) : Prop :=
    ∀ T : Finset I, T.card ≤ k → ∀ y z, legal a S T y z →
      fractional true a S (univ \ T) (univ \ T.image y) (univ \ T.image z)
/-- Every cross-part pair is covered by a triple. -/
def completePairs (a : I → V) (S : I → Finset V) : Prop :=
    (∀ i j, ∃ k, member a S i j k) ∧ (∀ i k, ∃ j, member a S i j k) ∧
    (∀ j k, ∃ i, member a S i j k)
end
/-! ## Deletions and the uniform construction -/
namespace Damage
variable {I V : Type}
variable [Fintype I] [Fintype V]
/-- The maximum number of deleted physical triples at any one vertex, separately in all three parts, is at most u. -/
def budget (R : I → V → V → Prop) (u : ℕ) : Prop := by
  classical
  exact (∀ i, (univ.filter fun p : V × V => R i p.1 p.2).card ≤ u) ∧
    (∀ j, (univ.filter fun p : I × V => R p.1 j p.2).card ≤ u) ∧
    (∀ k, (univ.filter fun p : I × V => R p.1 p.2 k).card ≤ u)
variable [DecidableEq I] [AddCommGroup V] [DecidableEq V]
/-- An integer unit table supported on the induced residual edges outside the deletion mask. -/
def signed (a : I → V) (S : I → Finset V) (T : Finset I) (y z : I → V)
    (R : I → V → V → Prop) : Prop :=
  ∃ w : I → V → V → ℤ,
    (∀ i b c, w i b c ≠ 0 →
      i ∉ T ∧ b ∉ T.image y ∧ c ∉ T.image z ∧ offset a i b c ∈ S i ∧ ¬ R i b c) ∧
    (∀ i, (∑ b, ∑ c, w i b c) = if i ∈ T then 0 else 1) ∧
    (∀ b, (∑ i, ∑ c, w i b c) = if b ∈ T.image y then 0 else 1) ∧
    (∀ c, (∑ i, ∑ b, w i b c) = if c ∈ T.image z then 0 else 1)
/-- A rational unit table positive exactly on surviving edges inside the remaining box. -/
def positive (a : I → V) (S : I → Finset V) (T : Finset I) (y z : I → V)
    (R : I → V → V → Prop) : Prop :=
    let X := univ \ T
    let Y := univ \ T.image y
    let Z := univ \ T.image z
    ∃ w : I → V → V → ℚ,
      (∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z,
        (member a S i j k ∧ ¬ R i j k → 0 < w i j k) ∧
        (¬ (member a S i j k ∧ ¬ R i j k) → w i j k = 0)) ∧
      (∀ i ∈ X, (∑ j ∈ Y, ∑ k ∈ Z, w i j k) = 1) ∧
      (∀ j ∈ Y, (∑ i ∈ X, ∑ k ∈ Z, w i j k) = 1) ∧
      (∀ k ∈ Z, (∑ i ∈ X, ∑ j ∈ Y, w i j k) = 1)
end Damage
/-! ## Binary thresholds and the two exact minimisations -/
section
/-- Claimed minimum for strategic acceptance, including the exceptional side four. -/
def strategicCount (d m : ℕ) : ℕ :=
  if d = 2 then 24 else m * (m + 3 * (d-1))
/-- Claimed minimum when the signed criterion must survive all short histories. -/
def universalCount (d m : ℕ) : ℕ := m * (m + d * (d-1))
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V]
  [Fintype V] [DecidableEq V]
/-- There is no pair of compatible column and symbol permutations. -/
def noPerfect (a : I → V) (S : I → Finset V) : Prop :=
  ¬ ∃ y z : I ≃ V, ∀ i, member a S i (y i) (z i)
/-- Every smaller depth passes and depth n fails. -/
def firstRejects (a : I → V) (S : I → Finset V) (n : ℕ) : Prop :=
  (∀ k < n, accepts a S k) ∧ ¬accepts a S n
/-- Signed unit margins survive every legal matching of size at most the given depth. -/
def everySigned (a : I → V) (S : I → Finset V) (n : ℕ) : Prop :=
  ∀ k ≤ n, allSigned a S k
/-- Both extremizers have all three pair shadows, actual rejection at
    exactly d-1 and simultaneous strict positivity after every short history. -/
def extremizer (a : I → V) (S : I → Finset V) (d M : ℕ) : Prop :=
  physicalSaturated a S ∧ (edges a S).card = M ∧ completePairs a S ∧
  firstRejects a S (d-1) ∧ positiveThrough a S (d-2)
/-- Attainable triple counts among saturated charts passing the specified recursive test. -/
def strategicSpectrum (I V : Type) [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Fintype V] [DecidableEq V] (d : ℕ) : Set ℕ :=
  {N | ∃ (a : I → V) (S : I → Finset V), physicalSaturated a S ∧
    accepts a S (d-2) ∧ (edges a S).card = N}
/-- Attainable triple counts among saturated charts satisfying the every-history signed condition. -/
def universalSpectrum (I V : Type) [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Fintype V] [DecidableEq V] (d : ℕ) : Set ℕ :=
  {N | ∃ (a : I → V) (S : I → Finset V), physicalSaturated a S ∧
    everySigned a S (d-2) ∧ (edges a S).card = N}
/-- First rejection levels attained by unmatchable charts. -/
def depths (I V : Type) [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Fintype V] [DecidableEq V] : Set ℕ :=
  {n | ∃ (a : I → V) (S : I → Finset V), noPerfect a S ∧ firstRejects a S n}
/-- Exact rejection bound, least counts and simultaneous attaining witnesses. Completeness and strict positivity are witness conclusions. -/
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
/-- The elementary binary group of rank d. -/
abbrev Binary (d : ℕ) := Fin d → ZMod 2
/-- One row name for each of the two-to-the-d positions. -/
abbrev Rows (d : ℕ) := Fin (2^d)
end
section
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V] {a : I → V} {S : I → Finset V} {k : ℕ}
/-- Both histories and damage sets are universally quantified. -/
def Resistant (a : I → V) (S : I → Finset V) (k : ℕ) : Prop :=
  physicalSaturated a S ∧ completePairs a S ∧ firstRejects a S (k+1) ∧
  positiveThrough a S k ∧ everySigned a S k ∧
  ∀ (T : Finset I), T.card ≤ k → ∀ y z, legal a S T y z →
    ∀ u (R : I → V → V → Prop), Damage.budget R u →
     ((4*T.card+3*u+3 ≤ Fintype.card V ∧ 4*(T.card+u) < Fintype.card V) ∨
      (T.card=0 ∧ 1 ≤ u ∧ 3*u+2 ≤ Fintype.card V ∧
        (4*u-1 ≤ Fintype.card V ∨ ∃ i, u < (S i).card))) →
     Damage.positive a S T y z R ∧ Damage.signed a S T y z R
end
/-! ## Arbitrary supports including repeated labels -/
namespace Host
variable {I : Type}
/-- A disjoint set of present physical triples with specified row set. -/
def legal (H : I → I → I → Prop) (T : Finset I) (y z : I → I) : Prop :=
  Set.InjOn y (T : Set I) ∧ Set.InjOn z (T : Set I) ∧ ∀ i ∈ T, H i (y i) (z i)
/-- No perfect matching, and a perfect matching after each single missing physical insertion. -/
def sat (H : I → I → I → Prop) : Prop :=
  (¬ ∃ y z : I ≃ I, ∀ i, H i (y i) (z i)) ∧
  ∀ (i b c : I), ¬H i b c → ∃ y z : I ≃ I, ∀ j, H j (y j) (z j) ∨ (j=i ∧ y j=b ∧ z j=c)
/-- Every pair from distinct parts extends to a triple. -/
def complete (H : I → I → I → Prop) : Prop :=
  (∀ i j, ∃ k, H i j k) ∧ (∀ i k, ∃ j, H i j k) ∧ (∀ j k, ∃ i, H i j k)
variable [Fintype I] [DecidableEq I]
open Classical in
/-- The physical triples of an arbitrary support. Each part has its own copy of I. -/
noncomputable def edges (H : I → I → I → Prop) : Finset (I × I × I) :=
  univ.filter (fun p => H p.1 p.2.1 p.2.2)
/-- Integer unit margins on the untouched vertices, with zero on erased coordinates. -/
def signed (H : I → I → I → Prop) (T : Finset I) (y z : I → I) : Prop :=
  ∃ w : I → I → I → ℤ,
    (∀ i b c, w i b c ≠ 0 → i ∉ T ∧ b ∉ T.image y ∧ c ∉ T.image z ∧ H i b c) ∧
    (∀ i, (∑ b, ∑ c, w i b c) = if i ∈ T then 0 else 1) ∧
    (∀ b, (∑ i, ∑ c, w i b c) = if b ∈ T.image y then 0 else 1) ∧
    (∀ c, (∑ i, ∑ b, w i b c) = if c ∈ T.image z then 0 else 1)
/-- Nonnegative rational unit margins, strict on every present residual edge if requested. -/
def fractional (strict : Bool) (H : I → I → I → Prop) (X Y Z : Finset I) : Prop :=
  ∃ w : I → I → I → ℚ,
    (∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z, 0 ≤ w i j k ∧
      (w i j k ≠ 0 → H i j k) ∧ (strict=true → H i j k → 0 < w i j k)) ∧
    (∀ i ∈ X, (∑ j ∈ Y, ∑ k ∈ Z, w i j k) = 1) ∧
    (∀ j ∈ Y, (∑ i ∈ X, ∑ k ∈ Z, w i j k) = 1) ∧
    (∀ k ∈ Z, (∑ i ∈ X, ∑ j ∈ Y, w i j k) = 1)
/-- The three projected perfect matching conditions on the survivors. -/
def pairTests (H : I → I → I → Prop) (X Y Z : Finset I) : Prop :=
    bip X Y (fun i j => ∃ k ∈ Z, H i j k) ∧
    bip X Z (fun i k => ∃ j ∈ Y, H i j k) ∧
    bip Y Z (fun j k => ∃ i ∈ X, H i j k)
/-- Recursive acceptance on arbitrary physical supports. Every surviving pivot has its own reply. -/
def test (H : I → I → I → Prop) : ℕ → Finset I → (I → I) → (I → I) → Prop
  | 0,T,y,z =>
    signed H T y z ∧ fractional false H (univ \ T) (univ \ T.image y) (univ \ T.image z) ∧
    pairTests H (univ \ T) (univ \ T.image y) (univ \ T.image z)
  | n+1,T,y,z =>
    let reply := fun i j k => i ∉ T ∧ j ∉ T.image y ∧ k ∉ T.image z ∧
        H i j k ∧ test H n (insert i T) (Function.update y i j) (Function.update z i k)
    (∀ i, i ∉ T → ∃ j k, reply i j k) ∧
    (∀ j, j ∉ T.image y → ∃ i k, reply i j k) ∧
    (∀ k, k ∉ T.image z → ∃ i j, reply i j k)
/-- Acceptance of a named support with no initially forced triples. -/
def passes (H : I → I → I → Prop) (n : ℕ) : Prop := test H n ∅ id id
/-- Every matching of at most k edges leaves signed margins and a strictly positive fractional table. -/
def certs (H : I → I → I → Prop) (k : ℕ) : Prop :=
  ∀ (T : Finset I), T.card ≤ k → ∀ y z, legal H T y z →
    signed H T y z ∧ fractional true H (univ \ T) (univ \ T.image y) (univ \ T.image z)
end Host
/-- One physical support at side M witnessing all conclusions of Theorem 11 simultaneously. -/
def SmallDepth (M k : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (H : I → I → I → Prop),
    Fintype.card I = M ∧ Host.sat H ∧ Host.complete H ∧
    (∀ j ≤ k, Host.passes H j) ∧ ¬Host.passes H (k+1) ∧
    Host.certs H k ∧ ((Host.edges H).card:ℝ) ≤ (M:ℝ)^2 + 26*(M:ℝ)^(7/5:ℝ)
/-! ## Principal conclusions of the paper -/
namespace Revision11
/-- Theorem 1. Every eligible side and depth admit one chart with both damage guarantees and the stated physical bound. -/
theorem sparse (m k : ℕ) [NeZero m] (hm : 11 ≤ m) (hk : 2 ≤ k) (range : k ≤ (m-3)/4) :
    ∃ (a : ZMod m → ZMod m) (S : ZMod m → Finset (ZMod m)),
      Resistant a S k ∧ m^2 ≤ (edges a S).card ∧
      (edges a S).card ≤ m^2 + 14*m*(Nat.sqrt m + k) ∧
      ((edges a S).card : ℝ) ≤ (m:ℝ)^2 + 14*((m:ℝ)^(3/2:ℝ)+m*k) := by sorry
end Revision11
/-- Theorem 2. The two minima differ starting at side 16. Both are attained with complete pair projections. -/
theorem theorem2 (d : ℕ) (hd : 2 ≤ d) :
    TheoremTwo (Rows d) (Binary d) d (2^d) := by sorry
/-- Theorem 11. A smaller excess with prescribed first rejection, for arbitrary physical sides in the indicated range. -/
theorem theorem11 (M k : ℕ) (hM : 243 ≤ M) (hk : 2 ≤ k)
    (hl : k ≤ ⌊(M:ℝ)^(1/5:ℝ)⌋₊ - 1) : SmallDepth M k := by sorry
/-! ## The sumset condition and dense addition -/
section
variable {I V : Type} [DecidableEq I] [AddCommGroup V]
/-- An offset selection attaining L on the rows in s. -/
def reach (S : I → Finset V) (s : Finset I) (L : V) : Prop :=
  ∃ f : I → V, (∀ i ∈ s, f i ∈ S i) ∧ ∑ i ∈ s, f i = L
/-- L is missing, but replacing one row by any of its missing offsets makes it reachable. -/
def saturated (S : I → Finset V) (s : Finset I) (L : V) : Prop :=
  ¬ reach S s L ∧ ∀ i ∈ s, ∀ u : V, u ∉ S i → reach S (s.erase i) (L - u)
/-- Rows with more than one choice among the specified rows. -/
def special (S : I → Finset V) (s : Finset I) : Finset I :=
  s.filter fun i => 1 < (S i).card
end
namespace Displacement
section
variable {I V : Type} [Fintype I] [Fintype V] [AddCommGroup V]
/-- Lemma 3. The matching condition for the full displacement chart. -/
theorem lemma3_match (hsize : Fintype.card I = Fintype.card V)
    (a : I → V) (S : I → Finset V) :
    (∃ y z : I ≃ V, ∀ i, member a S i (y i) (z i)) ↔ reach S univ (target a) := by sorry
end
variable {I V : Type} [AddCommGroup V] [Fintype V] [Fintype I]
/-- Lemma 3. A missing triple is prescribed by all three names. -/
theorem actual_saturation [DecidableEq I] (m : Fintype.card I = Fintype.card V)
    {a : I → V} {S : I → Finset V} :
    physicalSaturated a S ↔ saturated S univ (target a) := by sorry
end Displacement
/-- Lemma 4. A, B, C are the missing sets. Each exclusion inequality is strict. -/
theorem lemma4 {V W : Type} [Fintype V] [AddCommGroup V] [AddCommGroup W]
    {A B C : Finset V} {R : V → V → V → Prop} {u : ℕ} {f g h : V → W}
    (hu : Damage.budget R u)
    (hr : 2*B.card + 2*C.card + 4*u < Fintype.card V)
    (hc : 2*A.card + C.card + 2*u < Fintype.card V)
    (hm : 3*min A.card B.card < Fintype.card V)
    (hd : A.card + B.card + u < Fintype.card V)
    (eqn : ∀ x ∉ A, ∀ y ∉ B, x+y ∉ C → ¬ R x y (x+y) → f x + g y = h (x+y)) :
    ∃ (D : V →+ W) (p q : W),
      (∀ x ∉ A, f x = p + D x) ∧ (∀ y ∉ B, g y = q + D y) ∧
      (∀ z ∉ C, h z = p + q + D z) := by sorry
/-! ## Real span and signed obstruction -/
namespace Balance
/-- Disjoint row, column and symbol names, including removed vertices. -/
abbrev Nodes (I V : Type) := I ⊕ V ⊕ V
variable {I V : Type}
/-- Embed a row name into the disjoint vertex set. -/
def row (i : I) : Nodes I V := .inl i
/-- Embed a column name into the disjoint vertex set. -/
def col (j : V) : Nodes I V := .inr (.inl j)
/-- Embed a symbol name into the disjoint vertex set. -/
def symb (k : V) : Nodes I V := .inr (.inr k)
end Balance
namespace Slack
open Balance
variable {I V : Type} [DecidableEq I] [DecidableEq V]
/-- Real vectors of margins on the disjoint vertex set. -/
abbrev Plane (I V : Type) := Nodes I V → ℝ
/-- One coordinate vector. -/
def unitV (x : Nodes I V) : Plane I V := Pi.single x 1
/-- Unsigned incidence column of a single physical triple. -/
def edgeVector (i : I) (j k : V) : Plane I V :=
  unitV (row i) + unitV (col j) + unitV (symb k)
/-- The incidence span contains every balanced vector supported on the surviving vertices. -/
def RealSpan (H : I → V → V → Prop) (X : Finset I) (Y Z : Finset V) : Prop :=
  ∀ (p : I → ℝ) (q w : V → ℝ),
    (∑ i ∈ X,p i) = (∑ j ∈ Y,q j) → (∑ i ∈ X,p i) = (∑ k ∈ Z,w k) →
     (∑ i ∈ X,p i • (unitV (row i) : Plane I V)) +
     (∑ j ∈ Y,q j • (unitV (col j) : Plane I V)) +
     (∑ k ∈ Z,w k • (unitV (symb k) : Plane I V)) ∈
     Submodule.span ℝ {e | ∃ i ∈ X, ∃ j ∈ Y, ∃ k ∈ Z, H i j k ∧ e=edgeVector i j k}
section
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V]
variable (X E : Finset I) (Y Z : Finset V) (a : I → V) (R : I → V → V → Prop)
  (r u : ℕ)
/-- Undeleted neutral incidence. Residual vertex restrictions are imposed separately. -/
def live (i : I) (j k : V) : Prop := k = a i+j ∧ ¬ R i j k
end
end Slack
namespace Ten
variable {I V : Type} [AddCommGroup V]
/-- The subgroup of offsets on the rows that remain. -/
def generated (S : I → Finset V) (s : Finset I) : AddSubgroup V :=
  AddSubgroup.closure {x | ∃ j ∈ s, x ∈ S j}
/-- The number d(G) in the paper, as a genuine minimum on a finite group. -/
noncomputable def generators (G : Type) [AddCommGroup G] [Finite G] : ℕ :=
  sInf {n : ℕ | ∃ D : Finset G, D.card = n ∧ AddSubgroup.closure (D : Set G) = ⊤}
end Ten
section
open Slack
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V] {a : I → V} {S : I → Finset V} {T : Finset I}
  {y z : I → V} {R : I → V → V → Prop} {u : ℕ}
/-- Balanced real span on the neutral residual after the specified pins and mask. -/
def realRank (a : I → V) (T : Finset I) (y z : I → V)
    (R : I → V → V → Prop) : Prop :=
    RealSpan (live a R) (univ \ T) (univ \ T.image y) (univ \ T.image z)
/-- Lemma 5. After disjoint pins, positivity and real span use the first bound. Only the signed iff uses the second bound. -/
theorem lemma5 (h0 : ∀ i, 0 ∈ S i) (e : I ≃ V) (b : I)
    (ha : ∀ i, i ≠ b → a i = e i) (hleg : legal a S T y z)
    (hu : Damage.budget R u) (hm : 4*T.card+3*u+3 ≤ Fintype.card V) :
    realRank a T y z R ∧ Damage.positive a (fun _ => {0}) T y z R ∧
    Damage.positive a S T y z R ∧
    (4*(T.card+u) < Fintype.card V →
      (Damage.signed a S T y z R ↔
        target a - (∑ i ∈ T, offset a i (y i) (z i)) ∈ generated S (univ \ T))) := by sorry
end
/-- A single additive intercept guaranteeing all residual conclusions, uniformly in both budgets. -/
def Joint (C : ℤ) : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    [AddCommGroup V] (e : I ≃ V) (b : I)
    (a : I → V) (S : I → Finset V) (T : Finset I) (y z : I → V)
    (R : I → V → V → Prop) (u : ℕ),
    (∀ i,i≠b → a i=e i) → (∀ i, 0∈S i) → legal a S T y z → Damage.budget R u →
    4*((T.card:ℤ)+u)+C ≤ Fintype.card V →
    realRank a T y z R ∧ Damage.positive a (fun _ => {0}) T y z R ∧
    Damage.positive a S T y z R ∧
    (Damage.signed a S T y z R ↔ target a - (∑ i ∈ T, offset a i (y i) (z i)) ∈ generated S (univ \ T))
/-- The uniform additive constant three in the joint guarantee is best possible. -/
theorem lemma5_least : IsLeast {C : ℤ | Joint C} 3 := by sorry
/-! ## Two quantitative estimates -/
namespace Sharp.Quant
open Balance
variable {I V : Type}
/-- Restrict an edge relation to the surviving box. -/
def onBox (X : Finset I) (Y Z : Finset V) (K : I → V → V → Prop) (i : I) (j k : V) : Prop :=
  i ∈ X ∧ j ∈ Y ∧ k ∈ Z ∧ K i j k
open Classical in
/-- Count surviving incidences at one vertex, zero at removed vertices. -/
noncomputable def degree (X : Finset I) (Y Z : Finset V) (K : I → V → V → Prop) :
    Nodes I V → ℕ
  | .inl i => ((Y ×ˢ Z).filter fun p => onBox X Y Z K i p.1 p.2).card
  | .inr (.inl j) => ((X ×ˢ Z).filter fun p => onBox X Y Z K p.1 j p.2).card
  | .inr (.inr k) => ((X ×ˢ Y).filter fun p => onBox X Y Z K p.1 p.2 k).card
variable [Fintype I] [Fintype V]
/-- The maximum degree over the disjoint union of the three parts. -/
noncomputable def maxDegree (X : Finset I) (Y Z : Finset V) (K : I → V → V → Prop) : ℕ :=
  univ.sup (degree X Y Z K)
end Sharp.Quant
/-- A specified rational table has all three unit margins on the surviving box. -/
def tableUnit {I V : Type} (X : Finset I) (Y Z : Finset V) (w : I → V → V → ℚ) : Prop :=
  (∀ i ∈ X, (∑ j ∈ Y, ∑ k ∈ Z, w i j k) = 1) ∧
  (∀ j ∈ Y, (∑ i ∈ X, ∑ k ∈ Z, w i j k) = 1) ∧
  (∀ k ∈ Z, (∑ i ∈ X, ∑ j ∈ Y, w i j k) = 1)
section
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] [AddCommGroup V]
  {a : I → V} {S : I → Finset V} {T : Finset I} {y z : I → V}
  {R : I → V → V → Prop} {u : ℕ}
/-- Equation (8) on page 9. The same two tables obey the lower and perturbation bounds. -/
theorem retained_weights (h0 : ∀ i, 0 ∈ S i) (e : I ≃ V) (b : I)
    (ha : ∀ i, i ≠ b → a i = e i) (hl : legal a S T y z) (hu : Damage.budget R u)
    (hd : 8*(T.card+u+1) < Fintype.card V - T.card) :
    let n := Fintype.card V - T.card
    let η := T.card + u + 1
    let X := univ \ T
    let Y := univ \ T.image y
    let Z := univ \ T.image z
    let K := fun i j k => member a S i j k ∧ ¬ R i j k ∧ k ≠ a i + j
    let ℓ := Sharp.Quant.maxDegree X Y Z K
    let L := ((n:ℚ)-8*η)/(n*((n:ℚ)-5*η))
    let D := ((n:ℚ)-3*η-1)/(n*((n:ℚ)-η))
    ∃ w₀ w, tableUnit X Y Z w₀ ∧ tableUnit X Y Z w ∧ 0 < L ∧ L < D ∧
      (∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z,
        (¬Slack.live a R i j k → w₀ i j k = 0) ∧
        (¬(member a S i j k ∧ ¬R i j k) → w i j k = 0) ∧
        (member a S i j k ∧ ¬R i j k → 0 < w i j k) ∧
        (Slack.live a R i j k → D ≤ w₀ i j k ∧ |w i j k - w₀ i j k| ≤ 3*L/10 ∧
          D - 3*L/10 ≤ w i j k ∧ 7*L/10 < w i j k) ∧
        (K i j k → 0 < ℓ ∧ w i j k = ((n:ℚ)-8*η)/(10*n*ℓ))) ∧
      (ℓ = 0 → w = w₀) := by sorry
namespace Revision11
/-- Appendix B, neutral weights for independent sets of three holes per part. -/
theorem independent_holes (e : I ≃ V) (b : I) (ha : ∀ i,i≠b → a i=e i)
    (side : Fintype.card V=32) {C D : Finset V}
    (ht : T.card=3) (hc : C.card=3) (hd : D.card=3) :
    let X := univ \ T
    let Y := univ \ C
    let Z := univ \ D
    ∃ w : I → V → V → ℚ,
    (∀ i ∈ X, ∀ j ∈ Y, ∀ k ∈ Z,
        (k = a i + j → 16 / 725 ≤ w i j k) ∧ (k ≠ a i + j → w i j k = 0)) ∧
    (∀ i ∈ X, (∑ j ∈ Y, ∑ k ∈ Z, w i j k) = 1) ∧
    (∀ j ∈ Y, (∑ i ∈ X, ∑ k ∈ Z, w i j k) = 1) ∧
    (∀ k ∈ Z, (∑ i ∈ X, ∑ j ∈ Y, w i j k) = 1) := by sorry
end Revision11
end

/-! ## Boxes, product charts and two-pivot constraints -/
namespace Cyclic
variable {V : Type} [AddCommGroup V] [DecidableEq V]
/-- Translation of S by x stays in S. -/
def blocks (S : Finset V) (x : V) : Prop := ∀ s ∈ S, x + s ∈ S
/-- The inverse image of the missing values under the reflection about L. -/
def finalRow [Fintype V] (L : V) (S : Finset V) : Finset V :=
  Sᶜ.image (fun x => L - x)
variable {m : ℕ} [NeZero m] {w a b : ℕ}
/-- Residues represented by the integers from zero through w. -/
def low (m w : ℕ) [NeZero m] : Finset (ZMod m) :=
  univ.filter fun z => z.val ≤ w
/-- Multiples of a indexed from zero to b minus two. -/
def high (m a b : ℕ) : Finset (ZMod m) :=
  (range (b-1)).image fun j => (↑(a*j) : ZMod m)
/-- The coordinate rectangle of low and high digits. -/
def slots (a b : ℕ) : Finset (ℕ × ℕ) := (range (a-1)) ×ˢ (range (b-1))
/-- The sums of the allowed low and high digits. -/
def box (m a b : ℕ) : Finset (ZMod m) :=
  (slots a b).image fun p => (↑(a*p.2+p.1) : ZMod m)
/-- Lemma 6. Translation, both erosion identities and the reflected complement. -/
theorem lemma6 (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hab : a*b ≤ m) :
    (∀ z : ZMod m, blocks (box m a b) z → z=0) ∧
    (∀ z : ZMod m, (∀ x ∈ low m (a-2), z+x ∈ box m a b) ↔ z ∈ high m a b) ∧
    (∀ z : ZMod m, (∀ y ∈ high m a b, z+y ∈ box m a b) ↔ z ∈ low m (a-2)) ∧
    (∀ z : ZMod m, (∃ s ∈ box m a b, ∃ c ∈ finalRow (-1) (box m a b), s+c = z) ↔ z ≠ -1) := by sorry
end Cyclic
/-- Proposition 7. First rejection and physical size for the exhibited q-ary boards. -/
theorem proposition7 (q d : ℕ) [NeZero q] (hq : 3 ≤ q) (hd : 2 ≤ d) :
    ∃ (a : (Fin d → ZMod q) → (Fin d → ZMod q))
      (S : (Fin d → ZMod q) → Finset (Fin d → ZMod q)),
      Resistant a S (d-1) ∧ firstRejects a S d ∧
      (edges a S).card = q^d*(q^d+(d^2*(q-1)-d)) := by sorry
/-- Proposition 7 for every allowed placement. R comprises the d−1 rows of all axes.
The map h assigns one distinct non-root row to each coordinate interval. -/
theorem product_placement (q d : ℕ) [NeZero q] (hq : 3 ≤ q) (hd : 2 ≤ d)
    (j : Fin d) (R : Finset (Fin d → ZMod q)) (h : Fin d → Fin d → ZMod q)
    (size : R.card = d - 1) (one : -(Pi.single j (1 : ZMod q) : Fin d → ZMod q) ∈ R)
    (inj : Function.Injective h) (disj : ∀ i, h i ∉ R) :
    let a := Function.update (fun x : Fin d → ZMod q => x) 0 (fun _ => 1)
    let S := fun x : Fin d → ZMod q =>
      if x ∈ R then insert 0 (univ.biUnion fun l : Fin d =>
        ((univ : Finset (ZMod q)).erase 0).image (fun z => (Pi.single l z : Fin d → ZMod q)))
      else insert 0 ((univ.filter fun l => h l = x).biUnion fun l =>
        (univ.filter fun z : ZMod q => z.val ≤ q-2).image
          (fun z => (Pi.single l z : Fin d → ZMod q)))
    Resistant a S (d-1) ∧ firstRejects a S d ∧
    (edges a S).card = q^d*(q^d+(d^2*(q-1)-d)) := by sorry
section
-- Use the canonical ZMod ring for the span, exactly as in the source module.
attribute [-instance] ZMod.instField
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
/-- Linear span in the elementary binary group. -/
abbrev lin (A : Finset V) := Submodule.span (ZMod 2) (A : Set V)
end
section
open Module
variable {I V : Type} [DecidableEq I] [AddCommGroup V] [DecidableEq V]
variable {a : I → V} {S : I → Finset V} {T : Finset I} {y z : I → V}
variable {i : I} {j k : V}
variable [Fintype I] [Fintype V]
variable [Module (ZMod 2) V]
/-- Lemma 8. On the full board, the spans of two nonsingleton allowances intersect nontrivially. -/
theorem lemma8_physical (m : Fintype.card I = Fintype.card V) (hz : ∀ i, 0 ∈ S i)
    (hs : physicalSaturated a S) (ht : accepts a S (finrank (ZMod 2) V - 2))
    {j : I} (hi : i ∈ special S univ) (hj : j ∈ special S univ) (ne : i ≠ j) :
    ∃ x : V, x ≠ 0 ∧ x ∈ lin (S i) ∧ x ∈ lin (S j) := by sorry
/-- Lemma 9. A ternary allowance forces all other nonsingletons to have at least five elements. -/
theorem lemma9 (m : Fintype.card I = Fintype.card V) (hz : ∀ i, 0 ∈ S i)
    (hs : physicalSaturated a S) (ht : accepts a S (finrank (ZMod 2) V - 2))
    {j : I} (hi : i ∈ special S univ) (hj : j ∈ special S univ) (ne : i ≠ j)
    (h3 : (S i).card = 3) : 5 ≤ (S j).card := by sorry
end
namespace Nine
-- Use the canonical ZMod ring for the span, exactly as in the source module.
attribute [-instance] ZMod.instField
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]
variable {A B : Finset V}
/-- All pairwise sums of two sets. -/
def sumset (A B : Finset V) : Finset V := (A ×ˢ B).image (fun p => p.1 + p.2)
/-- Distinct points of B occupy distinct cosets of the span of A. -/
def separated (A B : Finset V) : Prop :=
  ∀ b ∈ B, ∀ c ∈ B, b + c ∈ lin A → b = c
/-- Shifts are counted in the subspace generated by the two rows. -/
def shifts (A B U : Finset V) : Finset V :=
  U.filter fun g => ∀ b ∈ B, g+b ∈ sumset A B
/-- The nine-shift count in the proof, starting from separation and intersection. -/
theorem nine_shifts (ha : 0 ∈ A) (hb : 0 ∈ B) (a3 : A.card=3) (b4 : B.card=4)
    (sep : separated A B)
    (meet : ∃ x : V, x ≠ 0 ∧ x ∈ lin A ∧ x ∈ lin B) :
    ∃ (U : Finset V) (h : V), (∀ x, x ∈ U ↔ x ∈ lin A ⊔ lin B) ∧
      h ∈ lin A ∧ h ∉ A ∧ U.card = 16 ∧ (sumset A B).card = 12 ∧
      (sumset B B).card = 7 ∧ U \ sumset A B = B.image (h + ·) ∧
      shifts A B U = U \ (sumset B B).image (h + ·) ∧
      (shifts A B U).card = 9 ∧ (shifts A B U \ A).card = 6 := by sorry
end Nine
section
variable {I V : Type} [DecidableEq I] [Fintype I] [AddCommGroup V] [DecidableEq V] [Fintype V]
variable {a : I → V} {S : I → Finset V}
/-- Lemma 10. Every nonsingleton generates under the exact-length signed hypothesis. -/
theorem lemma10_physical (hz : ∀ j, 0 ∈ S j) (hs : physicalSaturated a S)
    (hh : allSigned a S ((special S univ).card - 1)) {i : I} (hi : i ∈ special S univ) :
    AddSubgroup.closure (S i : Set V) = ⊤ := by sorry
/-- The corresponding physical lower bound. -/
theorem lemma10_count {m t : ℕ} (hm : Fintype.card V = m) (hrows : Fintype.card I = m)
    (ht : (special S univ).card = t) (hz : ∀ j, 0 ∈ S j)
    (hs : physicalSaturated a S) (hh : allSigned a S (t - 1)) :
    m * (m + t * generators V) ≤ (edges a S).card := by sorry
end
/-! ## Pure edge deletions and the oriented presentations -/
/-- Proposition 12. The precondition on u matters for near-permutation labels. -/
theorem proposition12 {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    [AddCommGroup V] {a : I → V} {S : I → Finset V} {R : I → V → V → Prop} {u : ℕ}
    (e : I ≃ V) (b : I) (ha : ∀ i, i ≠ b → a i=e i) (hz : ∀ i,0∈S i)
    (hu : Damage.budget R u) (pos : 1 ≤ u)
    (size : 3*u+2 ≤ Fintype.card V ∨ (a = e ∧ 3*u < Fintype.card V)) :
    realRank a ∅ (fun _ => 0) (fun _ => 0) R ∧
    Damage.positive a S ∅ (fun _ => 0) (fun _ => 0) R := by sorry
/-- Uniform additive intercept for strict full positivity under pure damage with u at least one. -/
def Pure (C : ℤ) : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    [AddCommGroup V] (e : I ≃ V) (b : I)
    (a : I → V) (S : I → Finset V) (R : I → V → V → Prop) (u : ℕ),
    (∀ i,i≠b → a i=e i) → (∀ i, 0∈S i) → Damage.budget R u → 1≤u →
    3*(u:ℤ)+C ≤ Fintype.card V →
    Damage.positive a S ∅ (fun _ => 0) (fun _ => 0) R
/-- Sharpness for positivity alone. -/
theorem proposition12_least : IsLeast {C : ℤ | Pure C} 2 := by sorry
namespace Ten
/-- Free integer margin coordinates. -/
abbrev Margins (I V : Type) := (I → ℤ) × (V → ℤ) × (V → ℤ)
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
/-- Basis vector at a row vertex. -/
def rowG (i : I) : Margins I V := (Pi.single i 1, 0, 0)
/-- Basis vector at a column vertex. -/
def colG (b : V) : Margins I V := (0, Pi.single b 1, 0)
/-- Basis vector at a symbol vertex. -/
def symG (c : V) : Margins I V := (0, 0, Pi.single c 1)
end Ten
namespace SignedPart
section
variable {I V W : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
variable {T : Finset I} {y z : I → V} {E : I → V → V → Prop}
/-- Kill each deleted vertex and identify the sum of row and column with the symbol for each retained edge. -/
inductive Relation (T : Finset I) (y z : I → V) (E : I → V → V → Prop) :
    Margins I V → Prop where
  | erasedRow {i} : i ∈ T → Relation T y z E (rowG i)
  | erasedCol {b} : b ∈ T.image y → Relation T y z E (colG b)
  | erasedSym {c} : c ∈ T.image z → Relation T y z E (symG c)
  | edge {i b c} : E i b c → Relation T y z E (rowG i + colG b - symG c)
/-- The subgroup generated by these oriented relations. -/
def relations (T : Finset I) (y z : I → V) (E : I → V → V → Prop) :
    AddSubgroup (Margins I V) := AddSubgroup.closure {x | Relation T y z E x}
/-- The additive quotient by the oriented relations. -/
abbrev Presentation (T : Finset I) (y z : I → V) (E : I → V → V → Prop) :=
  Margins I V ⧸ relations T y z E
end
section
variable {I V W : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V] [AddCommGroup W]
/-- Undeleted allowed triples on surviving physical vertices. -/
def Live (a : I → V) (S : I → Finset V) (T : Finset I) (y z : I → V)
    (R : I → V → V → Prop) (i : I) (b c : V) : Prop :=
  i ∉ T ∧ b ∉ T.image y ∧ c ∉ T.image z ∧ offset a i b c ∈ S i ∧ ¬ R i b c
/-- Oriented presentation with an edge mask and no forced vertices. -/
abbrev whole (a : I → V) (S : I → Finset V) (R : I → V → V → Prop) :=
  Presentation ∅ (fun _ => 0) (fun _ => 0) (Live a S ∅ (fun _ => 0) (fun _ => 0) R)
/-- Integral unit margins with the specified edge mask and no forced vertices. -/
abbrev unit (a : I → V) (S : I → Finset V) (R : I → V → V → Prop) : Prop :=
  Damage.signed a S ∅ (fun _ => 0) (fun _ => 0) R
end
end SignedPart
open SignedPart
section
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V] {a : I → V} {S : I → Finset V} {R : I → V → V → Prop} {u : ℕ}
/-- Theorem 13. Two abelian presentations and a criterion for the unit demand. -/
theorem theorem13 (card : Fintype.card I = Fintype.card V)
    (h0 : ∀ i, 0 ∈ S i) (hu : Damage.budget R u)
    (hmin : 2 ≤ u) (hm : 4*u-1 ≤ Fintype.card V)
    (few : Fintype.card V - (univ.image a).card ≤ u-1) :
    Nonempty (whole a (fun _ => {0}) R ≃+ ℤ × ℤ × V) ∧
    Nonempty (whole a S R ≃+ ℤ × ℤ × (V ⧸ generated S univ)) ∧
    (unit a S R ↔ target a ∈ generated S univ) := by sorry
end
section
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
 [AddCommGroup V] {a : I → V} {S : I → Finset V} {R : I → V → V → Prop}
/-- Corollary 14. Arbitrary row labels under a per-vertex deletion budget of one. -/
theorem corollary14 (card : Fintype.card I = Fintype.card V) (h0 : ∀ i, 0 ∈ S i)
    (hm : 2 ≤ Fintype.card V) (hu : Damage.budget R 1) :
    unit a S R ↔ target a ∈ generated S univ := by sorry
end
/-! ## The named pruned family -/
namespace Construction
variable {V : Type} [AddCommGroup V] [DecidableEq V] [Fintype V]
/-- Put a chosen target on the full group by adjusting the baseline of row zero. -/
def change (L : V) : V → V :=
  Function.update (fun v => v) 0 (-L - ∑ v : V, v)
end Construction
namespace FaceStatement
/-- Cyclic coordinate of order 2r+1. -/
abbrev T (r : ℕ) := ZMod (2*r+1)
/-- Original physical labels with a parity coordinate. -/
abbrev Label (r : ℕ) := ZMod 2 × T r
/-- Odd row labels with an extra position for the changed zero baseline. -/
abbrev J (r : ℕ) := Option (T r)
/-- Index set for the surviving window of r+1 even labels. -/
abbrev I (r : ℕ) := Fin (r+1)
/-- Index set for the r−1 ordinary surviving even rows. -/
abbrev Reg (r : ℕ) := Fin (r-1)
/-- Residual rows, including the distinguished row B. -/
abbrev Row (r : ℕ) := J r ⊕ Option (Reg r)
/-- Residual column or symbol labels. -/
abbrev Side (r : ℕ) := I r ⊕ T r
/-- Disjoint residual vertices. -/
abbrev Node (r : ℕ) := Row r ⊕ Side r ⊕ Side r
/-- A physical triple in the residual box. -/
abbrev Triple (r : ℕ) := Row r × Side r × Side r
/-- The two odd-row blocks are indexed by the even endpoint. -/
abbrev Core (r : ℕ) := (J r × I r) ⊕ (J r × I r) ⊕ (Reg r × T r)
/-- The identity and shift pairs of the distinguished row indexed by the odd column. -/
abbrev PairB (r : ℕ) := T r ⊕ T r
/-- Positions in the retained support, with the B pairs set apart. -/
abbrev Edge (r : ℕ) := Core r ⊕ PairB r
variable {r : ℕ}
/-- Index of an odd row. -/
def ox (j : J r) : Row r := .inl j
/-- Index of an ordinary even row. -/
def ex (i : Reg r) : Row r := .inr (some i)
/-- The distinguished surviving even row. -/
def B (r : ℕ) : Row r := .inr none
/-- Position of an even column or symbol. -/
def ev (i : I r) : Side r := .inl i
/-- Position of an odd column or symbol. -/
def od (y : T r) : Side r := .inr y
/-- Coordinate of a residual row. -/
def X (x : Row r) : Node r := .inl x
/-- Coordinate of a residual column. -/
def Y (y : Side r) : Node r := .inr (.inl y)
/-- Coordinate of a residual symbol. -/
def Z (z : Side r) : Node r := .inr (.inr z)
/-- Cyclic part of a displacement on the odd row block. -/
def disp (g : T r) (j : J r) : T r := j.getD g
/-- Cyclic label of a surviving even column. -/
def win (i : I r) : T r := r + (i.val : T r)
/-- Cyclic label of a surviving even symbol. -/
def out (i : I r) : T r := win i + r
/-- Cyclic displacement of an ordinary even row. -/
def step (i : Reg r) : T r := 2 * ((i.val : T r) + 1)
/-- Physical triples outside B after removal of the forced zeros. -/
def core (g : T r) : Core r → Triple r
  | .inl (j,i) => (ox j, ev i, od (win i + disp g j))
  | .inr (.inl (j,i)) => (ox j, od (out i - disp g j), ev i)
  | .inr (.inr (i,y)) => (ex i, od y, od (y + step i))
/-- Identity and shift triples on B. -/
def face : PairB r → Triple r
  | .inl y => (B r, od y, od y)
  | .inr y => (B r, od y, od (y-1))
/-- All retained triples in their explicit indexing. -/
def edge (g : T r) : Edge r → Triple r := Sum.elim (core g) face
/-- Signed identity subtotal chosen for attainment. -/
def optimal (r : ℕ) : ℤ :=
  if r = 1 then -1 else if r%2 = 0 then ((r/2:ℕ):ℤ)+1 else -((r/2:ℕ):ℤ)
/-- The changed baseline parameter g in the family at side 4r+2. -/
def chosen (r : ℕ) : T r := -((optimal r : ℤ) : T r)
/-- The claimed least negative mass on B. -/
def minimum (r : ℕ) : ℤ := max 1 ((r/2:ℕ):ℤ)
/-- Sum of negative parts of a signed coefficient vector. -/
def negative {E : Type} [Fintype E] (w : E → ℤ) : ℤ := ∑ e, max 0 (-w e)
/-- Negative mass restricted to B. The other rows are unrestricted. -/
def rowLoss (w : Edge r → ℤ) : ℤ := negative (fun e : PairB r => w (.inr e))
/-- The even unit step. -/
def u (r : ℕ) : Label r := (0,1)
/-- Required sum of offsets before pinning. -/
def L (g : T r) : Label r := (0,-g)
/-- The original two-choice allowance. -/
def small (r : ℕ) : Finset (Label r) := {0,u r}
/-- Baseline of the saturated chart. -/
def base (g : T r) := Construction.change (L g)
/-- The original allowances before forcing any triples. -/
def allow (g : T r) (x : Label r) : Finset (Label r) :=
  if x = u r then Cyclic.finalRow (L g) (small r)
  else if x = -u r then small r else {0}
/-- Physical row of pin j. -/
def px (j : Fin r) : Label r := (0,((2*r-1-2*j.val:ℕ) : T r))
/-- Column of pin j. -/
def py (j : Fin r) : Label r := (0,j.val)
/-- Symbol of pin j. -/
def pz (j : Fin r) : Label r := (0,((2*r-1-j.val:ℕ) : T r))
/-- Set of forced rows. -/
def pins (r : ℕ) := univ.image (px (r:=r))
/-- Recover the pin index on a forced row. -/
def index (x : Label r) := (2*r-1-x.2.val)/2
/-- Prescribed column on a forced row. -/
def takeY (x : Label r) : Label r := (0,index x)
/-- Prescribed symbol on a forced row. -/
def takeZ (x : Label r) : Label r := (0,((2*r-1-index x:ℕ) : T r))
/-- Recover the original row name from its residual index. -/
def rx : Row r → Label r
  | .inl none => 0
  | .inl (some z) => (1,z)
  | .inr none => -u r
  | .inr (some i) => (0,step i)
/-- Recover the original column from its residual index. -/
def cy : Side r → Label r
  | .inl i => (0,win i)
  | .inr y => (1,y)
/-- Recover the original symbol from its residual index. -/
def sz : Side r → Label r
  | .inl i => (0,out i)
  | .inr z => (1,z)
/-- Original row names surviving the pins. -/
abbrev rows (r : ℕ) : Finset (Label r) := univ \ pins r
/-- Original column names surviving the pins. -/
abbrev cols (r : ℕ) : Finset (Label r) := univ \ (pins r).image takeY
/-- Original symbol names surviving the pins. -/
abbrev syms (r : ℕ) : Finset (Label r) := univ \ (pins r).image takeZ
/-- Present triples excluding pairs with both endpoints even. Apply the pins separately. -/
def kept (g : T r) (x y z : Label r) : Prop :=
  member (base g) (allow g) x y z ∧ ¬(y.1 = 0 ∧ z.1 = 0)
/-- Residual membership before removal of forced zeros. -/
def raw (g : T r) (d : Triple r) : Prop :=
  member (base g) (allow g) (rx d.1) (cy d.2.1) (sz d.2.2)
/-- Both surviving column and symbol have even parity. -/
def evenPair (d : Triple r) : Prop := (cy d.2.1).1 = 0 ∧ (sz d.2.2).1 = 0
section
variable {K : Type} [CommRing K] {E : Type} [Fintype E]
/-- One residual coordinate vector over K. -/
def atom (K : Type) [CommRing K] (v : Node r) : Node r → K := Pi.single v 1
/-- Incidence vector of a residual triple. -/
def column (K : Type) [CommRing K] (d : Triple r) : Node r → K :=
  atom K (X d.1) + atom K (Y d.2.1) + atom K (Z d.2.2)
/-- Unsigned incidence map on the specified triple family. -/
def inc (K : Type) [CommRing K] (P : E → Triple r) : (E → K) →ₗ[K] Node r → K where
  toFun w := ∑ e, w e • column K (P e)
  map_add' := by intros; simp [add_smul,sum_add_distrib]
  map_smul' := by intros; simp [mul_smul,smul_sum]
/-- Every coordinate of the resulting margin vector is one. -/
def UnitMargins (P : E → Triple r) (w : E → K) : Prop := inc K P w = 1
/-- Combine a prescription on B with weights on the rest. -/
def assemble (b : PairB r → K) (u : Core r → K) : Edge r → K := Sum.elim u b
/-- Existence of a full unit table with the prescribed entries. -/
def Extends (g : T r) (b : PairB r → K) : Prop :=
  ∃ u : Core r → K, UnitMargins (edge g) (assemble b u)
/-- Total coefficient on the identity pairs. -/
def subtotal (b : PairB r → K) : K := ∑ y, b (.inl y)
end
section
variable {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
/-- A nonnegative unit table in the unpruned residual box, supported on present edges. -/
def Solution (g : T r) (w : Triple r → K) : Prop :=
  UnitMargins id w ∧ (∀ d, 0 ≤ w d) ∧ ∀ d, w d ≠ 0 → raw g d
/-- An edge that is zero in every such table. -/
def Necessary (K : Type) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (g : T r) (d : Triple r) : Prop :=
  raw g d ∧ ∀ w : Triple r → K, Solution g w → w d = 0
end
open Classical in
/-- The set of necessarily zero residual edges. -/
noncomputable def zeros (K : Type) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (g : T r) := univ.filter (Necessary K g)
/-- Existence of compatible residual permutations on retained edges. -/
def Perfect (g : T r) : Prop :=
  ∃ y z : Row r ≃ Side r, ∀ x, kept g (rx x) (cy (y x)) (sz (z x))
/-- The nonnegative real unit-margin polytope of the retained chart. -/
def polytope (g : T r) : Set (Edge r → ℝ) :=
  {w | UnitMargins (edge g) w ∧ ∀ e, 0 ≤ w e}
/-- Real dimension of the space of differences. -/
noncomputable def affDim {D : Type} [AddCommGroup D] [Module ℝ D] (s : Set D) :=
  Module.finrank ℝ (vectorSpan ℝ s)
/-- Restriction to the distinguished row. -/
def projectB (r : ℕ) (K : Type) [CommRing K] : (Edge r → K) →ₗ[K] (PairB r → K) where
  toFun w e := w (.inr e)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
/-- The attainable nonnegative projection onto that row. -/
abbrev projection (g : T r) := projectB r ℝ '' polytope g
/-- All tables in the polytope above a given prescription. -/
def fibre (g : T r) (b : PairB r → ℝ) : Set (Edge r → ℝ) :=
  {w | w ∈ polytope g ∧ projectB r ℝ w = b}
/-- Relative interior in the actual affine hull, with the subspace topology. -/
def Inside (g : T r) (b : PairB r → ℝ) : Prop :=
  b ∈ projection g ∧ projection g ∈ nhdsWithin b (affineSpan ℝ (projection g) : Set _)
end FaceStatement
section
open FaceStatement
/-- Proposition 15. One explicit pinned saturated chart, its forced-zero edges, the pruned face, actual depth and dimension. -/
theorem retained_face {r : ℕ} (hr : 0<r) :
    let g := chosen r
    Fintype.card (Label r) = 4*r+2 ∧
    Ten.physicalSaturated (base g) (allow g) ∧ completePairs (base g) (allow g) ∧
    (pins r).card = r ∧ Ten.legal (base g) (allow g) (pins r) takeY takeZ ∧
    (∀ x ∈ pins r, Ten.offset (base g) x (takeY x) (takeZ x) = 0) ∧
    Ten.signed (base g) (allow g) (pins r) takeY takeZ ∧
    fractional false (base g) (allow g) (rows r) (cols r) (syms r) ∧
    ¬fractional true (base g) (allow g) (rows r) (cols r) (syms r) ∧
    (∀ d : Triple r, Necessary ℝ g d ↔ raw g d ∧ evenPair d) ∧
    (zeros ℝ g).card = 1 + r + r*r/2 ∧ (zeros ℚ g).card = 1 + r + r*r/2 ∧
    (∀ d : Triple r, kept g (rx d.1) (cy d.2.1) (sz d.2.2) ↔ ∃ e, edge g e = d) ∧
    Function.Injective (edge g) ∧ Fintype.card (Edge r) = (r+1)*(6*r+5) ∧
    (∃ w : Edge r → ℚ, UnitMargins (edge g) w ∧ ∀ e, 0 < w e) ∧
    Host.signed (kept g) (pins r) takeY takeZ ∧ ¬ FaceStatement.Perfect g ∧
    (Host.test (kept g) 0 (pins r) takeY takeZ ∧ ¬Host.test (kept g) 1 (pins r) takeY takeZ) ∧
    affDim (polytope g) = 6*r*r + 2*r + 2 := by sorry
/-- Proposition 16. Exact integer prescription criterion, minimal negative mass on row B and projection dimensions. -/
theorem signed_prescription {r : ℕ} (hr : 0<r) :
    let g := chosen r
    (∀ b : PairB r → ℤ, FaceStatement.Extends g b ↔ ∑ e, b e = 1 ∧
      ((subtotal b : ℤ) : T r) = -g) ∧
    IsLeast {n | ∃ w : Edge r → ℤ, UnitMargins (edge g) w ∧ rowLoss w=n} (max 1 ((r/2:ℕ):ℤ)) ∧
    (∃ w : Edge r → ℤ, UnitMargins (edge g) w ∧ rowLoss w=minimum r ∧
        ∀ e : PairB r, |w (.inr e)| ≤ 1) ∧
    affDim (projection g) = 4*r+1 ∧
    (∀ b : PairB r → ℝ, Inside g b → affDim (fibre g b) = 6*r*r - 2*r + 1) := by sorry
end
/-! ## Uniform thresholds -/
namespace Threshold
/-- Both presentation isomorphisms and the signed unit equivalence. -/
def result {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    [AddCommGroup V] (a : I → V) (S : I → Finset V) (R : I → V → V → Prop) : Prop :=
  Nonempty (whole a (fun _ => {0}) R ≃+ ℤ × ℤ × V) ∧
  Nonempty (whole a S R ≃+ ℤ × ℤ × (V ⧸ generated S univ)) ∧
  (unit a S R ↔ target a ∈ generated S univ)
/-- Uniform guarantee, over all eligible physical rows and groups, for
an arbitrary predicate on budget u and side m. A false flag asks only
for the signed criterion. -/
def Works (full bijective : Bool) (range : ℕ → ℕ → Prop) : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    [AddCommGroup V] (a : I → V) (S : I → Finset V) (R : I → V → V → Prop)
    (u : ℕ), Fintype.card I = Fintype.card V → (∀ i, 0 ∈ S i) →
    Damage.budget R u → 2 ≤ u → range u (Fintype.card V) →
    (if bijective then Function.Bijective a else Fintype.card V - (univ.image a).card ≤ u-1) →
    if full then result a S R else (unit a S R ↔ target a ∈ generated S univ)
/-- Admissible leading coefficients with one common intercept for all sizes. -/
def slope (F : Type) [Field F] [LinearOrder F] (full bijective : Bool) : Set F :=
  {c | ∃ b : F, Works full bijective (fun u m => c*(u:F)+b ≤ m)}
/-- The universal guarantee of the abstract full quotient alone. -/
def Only (range : ℕ → ℕ → Prop) : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    [AddCommGroup V] (a : I → V) (S : I → Finset V) (R : I → V → V → Prop)
    (u : ℕ), Fintype.card I = Fintype.card V → (∀ i, 0 ∈ S i) →
    Damage.budget R u → 2 ≤ u → range u (Fintype.card V) →
    Fintype.card V - (univ.image a).card ≤ u-1 →
    Nonempty (whole a S R ≃+ ℤ × ℤ × (V ⧸ generated S univ))
end Threshold
/-- Theorem 17. Uniform coefficient four and additive constant minus one with growing missing-label budget, and bounds for bijections. -/
theorem theorem17 (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Archimedean F]
    (full : Bool) :
    IsLeast (Threshold.slope F full false) 4 ∧
    IsLeast {C : ℤ | Threshold.Works full false (fun u m => (4:ℤ)*u+C ≤ m)} (-1) ∧
    (4:F) ∈ Threshold.slope F full true ∧
    (∀ c ∈ Threshold.slope F full true, (3:F) ≤ c) ∧
    IsLeast {n : ℕ | Threshold.Works full false (fun u m => u=2 ∧ n ≤ m)} 7 := by sorry
/-- The presentation-only result. -/
theorem theorem17_abstract (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Archimedean F] :
    IsLeast {c : F | ∃ b : F, Threshold.Only (fun u m => c*(u:F)+b ≤ m)} 4 ∧
    IsLeast {C : ℤ | Threshold.Only (fun u m => (4:ℤ)*u+C ≤ m)} (-1) := by sorry
end Primrose
