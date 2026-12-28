module

public import V11
@[expose] public section

/-!
# Statement bridge for the pruned family

This module imports the checked project. The two interface declarations use a
single set of definitions for the public statement. The original files build
these definitions across several compilation units. The proof of each result
is a direct application of the corresponding v11 theorem by conversion.
-/
namespace Primrose
open Finset Ten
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
    affDim (polytope g) = 6*r*r + 2*r + 2 := by
  exact Primrose.proposition15 hr
/-- Proposition 16. Exact integer prescription criterion, minimal negative mass on row B and projection dimensions. -/
theorem signed_prescription {r : ℕ} (hr : 0<r) :
    let g := chosen r
    (∀ b : PairB r → ℤ, FaceStatement.Extends g b ↔ ∑ e, b e = 1 ∧
      ((subtotal b : ℤ) : T r) = -g) ∧
    IsLeast {n | ∃ w : Edge r → ℤ, UnitMargins (edge g) w ∧ rowLoss w=n} (max 1 ((r/2:ℕ):ℤ)) ∧
    (∃ w : Edge r → ℤ, UnitMargins (edge g) w ∧ rowLoss w=minimum r ∧
        ∀ e : PairB r, |w (.inr e)| ≤ 1) ∧
    affDim (projection g) = 4*r+1 ∧
    (∀ b : PairB r → ℝ, Inside g b → affDim (fibre g b) = 6*r*r - 2*r + 1) := by
  exact Primrose.proposition16 hr
end

end Primrose

namespace Primrose
open Finset Ten

private theorem coordinate_zero (q d : ℕ) [NeZero q] (hd : 2 ≤ d) :
    (∑ x : Fin d → ZMod q, x) = 0 := by
  funext j
  let e := Equiv.piSplitAt j (fun _ => ZMod q)
  rw [Finset.sum_apply, ← e.symm.sum_comp (fun x => x j), Fintype.sum_prod_type]
  have n : Fintype.card {x : Fin d // x ≠ j} = d - 1 := by
    simp
  refine sum_eq_zero (fun i _ => ?_)
  simp [e, Equiv.piSplitAt_symm_apply, n, ZMod.card,
    nsmul_eq_mul, Nat.cast_pow, zero_pow (show d-1 ≠ 0 by omega)]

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
    (edges a S).card = q^d*(q^d+(d^2*(q-1)-d)) := by
  intro a S
  let Q : Fin d → ℕ := fun _ => q
  let P := Scaling.Examples.placed (q:=Q) (by simpa using hd)
    (fun _ => hq) (by simpa using size) inj disj
  have base : a = Construction.change (ProductRows.missing Q) := by
    unfold a Construction.change
    have hz : (∑ x : ProductRows.Grid Q, x) = 0 := coordinate_zero q d hd
    rw [hz,sub_zero]
    have hneg : -ProductRows.missing Q = fun _ => 1 := by
      funext i
      simp [ProductRows.missing]
    rw [hneg]
  have card : Fintype.card (ProductRows.Grid Q) = q^d := by
    simp [ProductRows.Grid,Q,Fintype.card_pi,ZMod.card]
  have room := ProductRows.room_pow hd hq
  have run : Resistant a S (d-1) := by
    rw [base]
    exact Scaling.Examples.product_transfer P j one (by simp) (by rw [card]; omega)
  refine ⟨run,by simpa only [Nat.sub_add_cancel (show 1 ≤ d by omega)] using run.2.2.1,?_⟩
  have count : (∑ i,(S i).card) = q^d + (d^2*(q-1) - d) := by
    change (∑ i,(Scaling.Examples.lists Q R h i).card) = _
    rw [P.count,card]
    simp [Q,pow_two,mul_assoc]
  rw [edges_card,count]
  rw [show Fintype.card (Fin d → ZMod q) = q^d from card]
end Primrose

namespace Primrose
open Finset Ten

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
      (ℓ = 0 → w = w₀) := by
  intro n η X Y Z K ℓ L D
  obtain ⟨w₀,w,c,hL,hD,hne,h0d,hw⟩ := Revision11.quantitative h0 e b ha hl hu hd
  obtain ⟨hr,hc,hs⟩ := c.pair.neutralUnit
  obtain ⟨fr,fc,fs⟩ := c.pair.fullUnit
  refine ⟨w₀,w,⟨hr,hc,hs⟩,⟨fr,fc,fs⟩,hL,hD,?_,h0d⟩
  intro i hi j hj k hk
  have h := c.support i hi j hj k hk
  refine ⟨c.pair.offNeutral i hi j hj k hk, h.2, h.1, hne i hi j hj k hk, ?_⟩
  intro he
  have hp : 0 < ℓ := Sharp.Quant.degree_pos hi hj hk he
  exact ⟨hp,hw hp i hi j hj k hk he⟩
end
end Primrose
