module

public import Theorem11
public import Clap

@[expose] public section

/-! Simultaneous witnesses for §7 and the two all-history constructions.

Use the same construction and arithmetic parameters as Main's Theorem1
and Theorem11 files. Those existential statements hide the physical
labels. Here, before discarding them, apply the per-label theorems on
both branches. The generic tests are in Clap and its three prerequisites.
-/

namespace Primrose.Clap
open Finset Ten

theorem theorem1 (m k : ℕ) [NeZero m] (hm : 11 ≤ m) (hk : 2 ≤ k)
    (h : k ≤ (m-3)/4) :
    ∃ (a : ZMod m → ZMod m) (S : ZMod m → Finset (ZMod m)),
      Resistant a S k ∧ passesAll (Host.chart a id id S) k ∧
      (Ten.edges a S).card ≤ m^2 + 14*m*(Nat.sqrt m+k) := by
  obtain ⟨a,S,b,ha,h0,sat,pair,ct,gen,bound⟩ := cyclic_construction14 m k hm hk (by omega)
  have hR := transfer_special (Equiv.refl _) b ha h0 sat pair
    (k:=k) (by rw [ZMod.card];omega) ct gen
  refine ⟨a,S,hR,ordinary h0 (by rw [ZMod.card];omega) hR.2.2.2.1 hR.2.2.2.2.1,?_⟩
  rw [edges_card,ZMod.card]
  exact (Nat.mul_le_mul_left _ bound).trans (by apply le_of_eq;ring)

def SmallWithPins (M k : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (H : I → I → I → Prop),
    Fintype.card I = M ∧ Host.sat H ∧ Host.complete H ∧
    (∀ j ≤ k, Host.passes H j) ∧ ¬Host.passes H (k+1) ∧
    Host.certs H k ∧ passesAll H k ∧ ((Host.edges H).card:ℝ) ≤ (M:ℝ)^2 + 26*(M:ℝ)^(7/5:ℝ)

namespace PinnedFifth
open Scaling
variable {M a k : ℕ}

theorem small_branch (hM : 243 ≤ M) (ha : 3 ≤ a) (ha' : a < 6)
    (hlo : a^5 ≤ M) (hhi : M < (a+1)^5) (hk : 2 ≤ k) (hl : k ≤ a-1) :
    SmallWithPins M k := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨A,B,s,hA,co,_,_,eq,hB,_,smallE⟩ := small ha ha' hlo hhi
  obtain ⟨_,width,room⟩ := smallDepth ha ha' hlo hA hl
  have h : Cyclic.Fits M A B := ⟨by simp only [mem_insert,mem_singleton] at hA;omega,
    by omega,by omega⟩
  obtain ⟨S,⟨hz,hs,h1,ht,hgen⟩,count⟩ :=
    Cyclic.rectangles h co (by omega) hk width eq.symm
  let F := Construction.change (-1 : ZMod M)
  have hg : saturated S univ (target F) := by
    rw [show target F = _ from Construction.target_change _]
    exact hs
  have rr := transfer_special (Equiv.refl _) (0 : ZMod M) (a:=F)
    (fun _ hi => Construction.outside _ hi) hz hg
    (Construction.complete _ hz (Cyclic.one_not_zero (by omega)) h1)
    (by rw [ZMod.card];omega) ht hgen
  refine ⟨ZMod M,inferInstance,inferInstance,Host.chart F id id S,ZMod.card _,
    Host.ordinary_sat rr.1,Host.ordinary_complete rr.2.1,?_,?_,
    Host.unpadded rr.2.2.2.1 rr.2.2.2.2.1,
    ordinary hz (by rw [ZMod.card];omega) rr.2.2.2.1 rr.2.2.2.2.1,?_⟩
  · intro j hj
    exact (Host.ordinary_passes _).mpr (rr.2.2.1.1 _ (by omega))
  · exact fun p => rr.2.2.1.2 ((Host.ordinary_passes _).mp p)
  · rw [Host.ordinary_edges,edges_card,ZMod.card,count]
    exact smallEdgeReal le_rfl smallE

/-- Isolate the argument in which physical multiplicities differ from group order. -/
theorem pad {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {A : G → G} {S : G → Finset G} (p e : ℕ) (b : G) (hb : ∀ i,i≠b → A i=i)
    (hz : ∀ i,0 ∈ S i) (hs : saturated S univ (target A))
    (hc : completePairs A S) (hsp : (special S univ).card ≤ 3*k-1)
    (hg : ∀ T : Finset G,T.card ≤ k → generated S (univ \ T)=⊤)
    (no : ¬canA S (k+1) univ (target A)) (hct : (∑ i, (S i).card) ≤ Fintype.card G+e)
    (hk : 2 ≤ k) (hM : Fintype.card G + p=M)
    (size : 20*(k+p+2) < M-k) (narrow : 4*(k+1)+2*p+3*k+1 < Fintype.card G)
    (bound : (M+2*p)*(M+e) ≤ M^2+26*M*a^2) (hlo : a^5 ≤ M) : SmallWithPins M k := by
  obtain ⟨ap,cp,zp,Sp,h0,h₁,h₂,h₃,sat,pair,ec,full,reject⟩ :=
    padded_construction p k e b hb hz hs hc hsp hg no hct (by omega) (by omega) (by omega)
  have hcard : Fintype.card (G ⊕ Fin p) = Fintype.card G+p := by simp
  have pm := hcard.trans hM
  have cert : Host.certs (Host.chart ap cp zp Sp) k := by
    intro T ht y z legal
    refine ⟨padded_signed hcard h₁ h₂ h₃ h0 legal (by omega) (full T ht),
      CloneWeight.padded_positive hcard h₁ h₂ h₃ h0 legal (by omega)⟩
  obtain ⟨pre,fail⟩ := Host.depth_of_certs (by omega) cert reject
  rw [pm] at ec
  exact ⟨G ⊕ Fin p,inferInstance,inferInstance,_,pm,sat,pair,pre,fail,cert,
    padded h0 h₂ h₃ hcard.ge (by omega) cert, largeEdgeReal hlo (ec.trans bound)⟩

theorem large_branch (ha : 6 ≤ a)
    (hlo : a^5 ≤ M) (hhi : M < (a+1)^5) (hk : 2 ≤ k) (hl : k ≤ a-1) :
    SmallWithPins M k := by
  obtain ⟨b,c,p,eq,hb,hc,hp,prod,size,room⟩ := large ha hlo hhi
  let q : Fin 3 → ℕ := ![a,b,c]
  have hi : ∀ j, k-1+2 ≤ q j := by
    intro j
    fin_cases j <;> simp [q] <;> omega
  have nz : ∀ j, NeZero (q j) := fun j => ⟨by have := hi j;omega⟩
  let G := ProductRows.Grid q
  have count : Fintype.card G = a*b*c := by
    simp [G,ProductRows.Grid,Fintype.card_pi,ZMod.card,Fin.prod_univ_three,q,mul_assoc]
  have mc : Fintype.card G + p = M := by omega
  have big : 4*(k+1)+2*p+3*k+1 < Fintype.card G := by omega
  have wide : 20*(k+p+2) < M-k := by omega
  have index : Fintype.card (Fin 3) - 1 + Fintype.card (Fin 3)*(k-1) ≤ Fintype.card G := by
    rw [Fintype.card_fin];omega
  obtain ⟨A,S,bad,ha',hz,sat,pair,ct,gen,rej,num⟩ :=
    heterogeneous_construction q (k-1) (by simp) (by omega) hi index
  have hq : Fintype.card (Fin 3)-1+(k-1) = k+1 := by rw [Fintype.card_fin];omega
  rw [hq,Nat.add_sub_cancel] at gen
  rw [hq] at rej
  rw [Fintype.card_fin] at ct
  have coef : Fintype.card (Fin 3) * (∑ j, (q j-1)) - Fintype.card (Fin 3) = 3*(a+b+c)-12 := by
    simp [q,Fin.sum_univ_three];omega
  rw [coef] at num
  exact pad p _ bad ha' hz sat pair (by omega) gen rej num.le hk mc wide big prod hlo
end PinnedFifth

/-- The explicit uniform bound in Theorem 11 implies its big-O statement. -/
theorem theorem11 (M k : ℕ) (hM : 243 ≤ M) (hk : 2 ≤ k)
    (hl : k ≤ ⌊(M:ℝ)^(1/5:ℝ)⌋₊ - 1) : SmallWithPins M k := by
  obtain ⟨ha,lo,hi⟩ := Scaling.floorFifth hM
  by_cases flag : 6 ≤ ⌊(M:ℝ)^(1/5:ℝ)⌋₊
  · exact PinnedFifth.large_branch flag lo hi hk hl
  · exact PinnedFifth.small_branch hM ha (by omega) lo hi hk hl

end Primrose.Clap
