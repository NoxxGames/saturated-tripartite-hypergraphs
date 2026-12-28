module

public import Oriented

@[expose] public section

/-! The presentation argument for any family with regular potentials.
The three generating cosets have coordinates (1,0,aᵢ), (0,1,y), (1,1,z).
All displacement coordinates are reduced modulo the remaining allowances. -/
namespace Primrose
open Ten Finset
namespace SignedPart

variable {I V W : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V] [AddCommGroup W]
variable {a : I → V} {S : I → Finset V} {T : Finset I}
  {y z : I → V} {R : I → V → V → Prop} {u : ℕ}

/-- Free balances and the label coordinate of a generator. -/
def coordinates (a : I → V) (T : Finset I) (y z : I → V) (φ : V →+ W) :
    Margins I V →+ ℤ × ℤ × W :=
  evaluate (fun i => if i ∈ T then 0 else (1,0,φ (a i)))
           (fun b => if b ∈ T.image y then 0 else (0,1,φ b))
           (fun c => if c ∈ T.image z then 0 else (1,1,φ c))

theorem onto (card : Fintype.card I = Fintype.card V) (hm : 2*T.card < Fintype.card V)
    (φ : V →+ W) (hs : Function.Surjective φ) :
    Function.Surjective (coordinates a T y z φ) := by
  let K := (coordinates a T y z φ).range
  have pairs (w : W) : ∃ b t, b ∉ T.image y ∧ b+t ∉ T.image y ∧ φ t = w := by
    obtain ⟨t,rfl⟩ := hs w
    have ly : (T.image y).card ≤ T.card := card_image_le
    obtain ⟨b,hb,hbt⟩ := ((Most.outside (T.image y)).both
      ((Most.outside (T.image y)).via (Equiv.addRight t))).pick (by omega)
    exact ⟨b,t,hb,hbt,rfl⟩
  have hcol (v : V) (hv : v ∉ T.image y) : (0,1,φ v) ∈ K :=
    ⟨colG v, by rw [coordinates,evaluate_col,ite_eq_right hv]⟩
  have inc (w : W) : (0,0,w) ∈ K := by
    obtain ⟨b,t,hb,hbt,rfl⟩ := pairs w
    simpa only [Prod.mk_sub_mk, sub_self,map_add,add_sub_cancel_left] using
      K.sub_mem (hcol _ hbt) (hcol _ hb)
  obtain ⟨c, h₁, hc⟩ := exists_mem_notMem_of_card_lt_card
    (show (T.image y).card < (univ : Finset V).card by
     rw [card_univ];exact lt_of_le_of_lt card_image_le (by omega))
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (univ : Finset I).card by rw [card_univ,card];omega)
  have hrow : (1,0,φ (a i)) ∈ K := ⟨rowG i, by rw [coordinates,evaluate_row,ite_eq_right hi]⟩
  have hr : (1,0,(0:W)) ∈ K := by
    have he : ((1,0,φ (a i)) - (0,0,φ (a i)) : ℤ × ℤ × W) = (1,0,0) := by
      apply Prod.ext; · simp
      apply Prod.ext <;> simp
    rw [← he]
    exact K.sub_mem hrow (inc (φ (a i)))
  have ht : (0,1,(0:W)) ∈ K := by
    simpa using K.sub_mem (hcol c hc) (inc (φ c))
  rintro ⟨i,j,w⟩
  apply AddMonoidHom.mem_range.mp
  change (i,j,w) ∈ K
  simpa using K.add_mem (K.add_mem (K.zsmul_mem hr i) (K.zsmul_mem ht j)) (inc w)

variable {φ : V →+ W}

theorem ker_left (H : generated S (univ \ T) ≤ φ.ker) :
    relations T y z (Live a S T y z R) ≤ (coordinates a T y z φ).ker := by
  apply relations_le
  · intro i hi
    rw [coordinates,evaluate_row,ite_eq_left hi]
  · intro j hj
    rw [coordinates,evaluate_col,ite_eq_left hj]
  · intro k hk
    rw [coordinates,evaluate_sym,ite_eq_left hk]
  intro i b c h
  obtain ⟨hi,hb,hc,hoff,_⟩ := h
  have he : φ (c-b-a i) = 0 :=
    AddMonoidHom.mem_ker.mp (H (AddSubgroup.subset_closure
      (k := {x | ∃ j ∈ univ \ T, x ∈ S j}) ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩,hoff⟩))
  rw [map_sub,map_sub,sub_eq_zero,sub_eq_iff_eq_add] at he
  simp only [coordinates,evaluate_row,evaluate_col,evaluate_sym,ite_eq_right hi,ite_eq_right hb,
    ite_eq_right hc, Prod.mk_add_mk,add_zero,zero_add,he]

variable {U : Type} [AddCommGroup U]

def decoder (p q : U) (D : W →+ U) : ℤ × ℤ × W →+ U :=
  AddMonoidHom.mk' (fun m => m.1 • p + m.2.1 • q + D m.2.2)
    (by intro x y; simp only [Prod.fst_add, Prod.snd_add,add_smul,map_add];abel)

theorem factor (reg : Regular a S T y z R) :
    let N := generated S (univ \ T)
    let Q := QuotientAddGroup.mk' (relations T y z (Live a S T y z R))
    ∃ F : ℤ × ℤ × (V ⧸ N) →+ Presentation T y z (Live a S T y z R),
        Q = F.comp (coordinates a T y z (QuotientAddGroup.mk' N)) := by
  intro N Q
  obtain ⟨D,p,q,hf,hg,hh,hk⟩ := reg _ _ _ (imposed_laws T y z (Live a S T y z R))
  let L := QuotientAddGroup.lift N D hk
  refine ⟨decoder p q L, same_hom ?_ ?_ ?_⟩
  · intro i
    rw [AddMonoidHom.comp_apply,coordinates,evaluate_row]
    by_cases hi : i ∈ T
    · rw [ite_eq_left hi,map_zero]
      exact imposed (.erasedRow hi)
    · rw [ite_eq_right hi]
      simpa [decoder,L,Q] using (hf i hi)
  · intro j
    rw [AddMonoidHom.comp_apply,coordinates,evaluate_col]
    by_cases hj : j ∈ T.image y
    · rw [ite_eq_left hj,map_zero]
      exact imposed (.erasedCol hj)
    · rw [ite_eq_right hj]
      simpa [decoder,L,Q] using (hg j hj)
  · intro k
    rw [AddMonoidHom.comp_apply,coordinates,evaluate_sym]
    by_cases hk' : k ∈ T.image z
    · rw [ite_eq_left hk',map_zero]
      exact imposed (.erasedSym hk')
    · rw [ite_eq_right hk']
      simpa [decoder,L,Q] using (hh k hk')

theorem exact_kernel (reg : Regular a S T y z R) :
    relations T y z (Live a S T y z R) =
      (coordinates a T y z (QuotientAddGroup.mk' (generated S (univ \ T)))).ker := by
  apply le_antisymm
  · exact ker_left (by rw [QuotientAddGroup.ker_mk'])
  obtain ⟨F,H⟩ := factor reg
  intro x hx
  apply (QuotientAddGroup.eq_zero_iff x).mp
  rw [← QuotientAddGroup.mk'_apply, H, AddMonoidHom.comp_apply, AddMonoidHom.mem_ker.mp hx,
    map_zero]

theorem presentation (reg : Regular a S T y z R)
    (card : Fintype.card I = Fintype.card V) (hm : 2*T.card < Fintype.card V) :
    Nonempty (Presentation T y z (Live a S T y z R) ≃+
      ℤ × ℤ × (V ⧸ generated S (univ \ T))) := by
  let N := generated S (univ \ T)
  let φ := QuotientAddGroup.mk' N
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq (exact_kernel reg)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (onto card hm φ
      (QuotientAddGroup.mk'_surjective N)))⟩

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem zero_generated (F : Finset I) : generated (fun _ : I => ({0} : Finset V)) F = ⊥ := by
  apply bot_unique
  apply (AddSubgroup.closure_le _).mpr
  rintro x ⟨i,_,h⟩
  exact AddSubgroup.mem_bot.mpr (mem_singleton.mp h)

theorem presentation_neutral (reg : Regular a (fun _ => {0}) T y z R)
    (card : Fintype.card I = Fintype.card V) (hm : 2*T.card < Fintype.card V) :
    Nonempty (Presentation T y z (Live a (fun _ => {0}) T y z R) ≃+ ℤ × ℤ × V) := by
  obtain ⟨e⟩ := presentation reg card hm
  have h := zero_generated (V := V) (univ \ T)
  exact ⟨e.trans (AddEquiv.prodCongr (AddEquiv.refl _)
    (AddEquiv.prodCongr (AddEquiv.refl _)
     ((QuotientAddGroup.quotientAddEquivOfEq h).trans QuotientAddGroup.quotientBot)))⟩

end Primrose.SignedPart
