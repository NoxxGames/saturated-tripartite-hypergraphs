module

public import LastEdge
public import QuotientFailure

@[expose] public section

/-! The actual last edge of Appendix D, including the residual quotient. -/
namespace Primrose.SignedPart.Lift
open Pattern Finset Ten

abbrev Four (s : ℕ) := Board (ZMod 4) s
variable {s : ℕ} [NeZero s]

def lastR (s : ℕ) [NeZero s] : Four s → Four s → Four s → Prop :=
  once (four.deleted change4) (0,1) (0,0) (2,1)

theorem last_positive (hs : 5 ≤ s) :
    Damage.positive (four.base change4) four.lists ∅ (fun _ => 0) (fun _ => 0) (lastR s) := by
  let b := four.fibre (s:=s) change4
  let W := coarseLift b four.W
  have ex : ((0,1) : Four s) ≠ (2,1) :=
    fun h => (by decide : (0:ZMod 4) ≠ 2) (congrArg Prod.fst h)
  have nx : (1:ZMod s) ≠ 0 := by
    have h := ZMod.val_natCast_of_lt (show 1<s by omega)
    simpa using (show (1:ZMod s) ≠ 0 from fun e => by simp [e] at h)
  have vx : ((0,1) : Four s) ≠ 0 := fun h => nx (congrArg Prod.snd h)
  have vy : ((2,1) : Four s) ≠ 0 :=
    fun h => (by decide : (2:ZMod 4) ≠ 0) (congrArg Prod.fst h)
  have p : W (0,1) (0,0) (2,1) = 16 := by
    have m : four.W 0 0 2 = 16 := by decide +kernel
    have v : four.D 2 - four.C 0 - four.F 0 = 0 := by decide +kernel
    simp [W,coarseLift,b,Pattern.fibre,change4,vx,m,v]
  have tw : ∀ y z, W (0,1) y z = W (2,1) y z := by
    intro y z
    have e : four.F 0 = four.F 2 := by decide +kernel
    have h : ∀ i j, four.W 0 i j = four.W 2 i j := by decide +kernel
    simp only [W,coarseLift,b,Pattern.fibre,change4,ite_eq_right vx,ite_eq_right vy,e,h]
  have subs (i j k : Four s) :
      (survives (four.base change4) four.lists (four.deleted change4) i j k → 0 < W i j k) ∧
      (¬survives (four.base change4) four.lists (four.deleted change4) i j k → W i j k = 0) := by
    rw [support valid4 _]
    unfold W coarseLift b
    split
    · rename_i hi
      simp [hi]
    · rename_i hi
      simp [hi]
  have tot := lift_totals b four.W four.mass valid4.wrow valid4.wcol valid4.wsym
  exact twin_transfer _ _ _ _ ex W (by rw [p];norm_num)
    (by rw [p,ZMod.card,show four.mass = 56 from rfl]
        have hh : 5 ≤ (s:ℚ) := by exact_mod_cast hs
        push_cast
        linarith) tw subs tot.1 tot.2.1 tot.2.2

theorem last_exact (_hs : 5 ≤ s) : Damage.budget (lastR s) (s+1) ∧ ¬Damage.budget (lastR s) s := by
  refine ⟨once_budget (budget valid4 _) _ _ _,?_⟩
  classical
  intro h
  let point : Four s × Four s := ((0,1),(2,1))
  let A := fun v : ZMod s => (((1,v),(1,v)) : Four s × Four s)
  have hinj : Function.Injective A := fun _ _ e => congrArg (fun x => x.1.2) e
  have hno : point ∉ univ.image A := by
    rintro hh
    obtain ⟨v,_,he⟩ := mem_image.mp hh
    exact (by decide : (1:ZMod 4) ≠ 0) (congrArg (fun q => q.1.1) he)
  let F := univ.filter (fun q : Four s × Four s => lastR s q.1 (0,0) q.2)
  have he : F.card ≤ s := h.2.1 (0,0)
  have hin : insert point (univ.image A) ⊆ F := by
    intro q hq
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hq with e|e
    · subst q
      exact Or.inr ⟨rfl,rfl,rfl⟩
    · obtain ⟨v,_,rfl⟩ := mem_image.mp e
      have hh : ((1,v) : Four s) ≠ 0 :=
        fun eq => (by decide : (1:ZMod 4) ≠ 0) (congrArg Prod.fst eq)
      left
      refine ⟨by change bad4 1 0;exact Or.inl ⟨rfl,rfl⟩,?_⟩
      change ((1,v) : Four s) = (0,0) + (b4 1,change4 (1,v))
      rw [show (0,0) = (0:Four s) from rfl,zero_add,show b4 1 = 1 by decide]
      simp [change4,hh]
  have hc := (card_le_card hin).trans he
  rw [card_insert_of_notMem hno,card_image_of_injective _ hinj,card_univ,ZMod.card] at hc
  omega

theorem last_fail (hs : 5 ≤ s) : ¬unit (four.base change4) four.lists (lastR s) := by
  rintro ⟨w,hw,eq⟩
  refine nodemand4 hs ⟨w,?_,eq⟩
  intro i j k ne
  obtain ⟨a,b,c,d,e⟩ := hw i j k ne
  exact ⟨a,b,c,d,fun r => e (Or.inl r)⟩

end Primrose.SignedPart.Lift
