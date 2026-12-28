module

public import ActualQuotient

@[expose] public section

namespace Primrose.SignedPart.Lift
open Pattern Finset Ten
variable {s : ℕ} [NeZero s]

omit [NeZero s] in
theorem three_connected : Connected three (s:=s) Prod.snd
    (fun i => if i=0 then 0 else 1) := by
  refine ⟨valid3,by decide,?_,?_⟩
  · intro x
    exact ⟨(0,x), by simp [tag,three,threeDigit]⟩
  · simp only [three,bad3];decide +kernel

omit [NeZero s] in
theorem four_connected : Connected four (s:=s) change4 ZMod.val := by
  refine ⟨valid4,by decide,?_,?_⟩
  · intro x
    have ne : ((2,x) : Board (ZMod 4) s) ≠ 0 :=
      fun h => (by decide : (2 : ZMod 4) ≠ 0) (congrArg Prod.fst h)
    exact ⟨(2,x),by simp [tag,four,change4,show fourDigit 2 = 0 by decide,ne]⟩
  · simp only [four,bad4];decide +kernel

theorem actual_three (s : ℕ) [NeZero s] :
    Nonempty (whole (three.base (s:=s) Prod.snd) three.lists (three.deleted Prod.snd) ≃+
      ℤ × ℤ × ZMod s) := Pattern.quotient three_connected

theorem actual_four (s : ℕ) [NeZero s] :
    Nonempty (whole (four.base (s:=s) change4) four.lists (four.deleted change4) ≃+
      ℤ × ℤ × ZMod s) := Pattern.quotient four_connected

/-- An arbitrary isomorphism cannot hide the torsion obstruction: the two
integer coordinates of the image of a finite-order element must vanish. -/
theorem not_equiv {W : Type} [AddCommGroup W] (m : ℕ) (hn : ¬s ∣ m)
    (kill : ∀ w : W, m • w = 0) :
    ¬ Nonempty ((ℤ × ℤ × ZMod s) ≃+ ℤ × ℤ × W) := by
  rintro ⟨e⟩
  let x := ((0,0,1) : ℤ × ℤ × ZMod s)
  have hx : s • x = 0 := by simp [x,nsmul_eq_mul]
  have h : s • (e x) = 0 := by rw [← map_nsmul,hx,map_zero]
  obtain ⟨u,v,w,eq⟩ : ∃ u v w, e x = (u,v,w) := ⟨_,_,_,rfl⟩
  rw [eq, Prod.smul_mk, Prod.smul_mk] at h
  have first : (s:ℤ) * u = 0 := by simpa only [nsmul_eq_mul] using
    (show s • u = (0:ℤ) from congrArg Prod.fst h)
  have second : (s:ℤ) * v = 0 := by simpa only [nsmul_eq_mul] using
    (show s • v = (0:ℤ) from congrArg (fun a => a.2.1) h)
  have hu := (mul_eq_zero.mp first).resolve_left (Int.natCast_ne_zero.mpr (NeZero.ne _))
  have hv := (mul_eq_zero.mp second).resolve_left (Int.natCast_ne_zero.mpr (NeZero.ne _))
  have q : m • x = 0 := by
    apply e.injective
    rw [map_nsmul,map_zero,eq,hu,hv,Prod.smul_mk,Prod.smul_mk,smul_zero,kill]
    rfl
  have hq : m • (1:ZMod s) = 0 := congrArg (fun w => w.2.2) q
  rw [nsmul_eq_mul,mul_one] at hq
  exact hn ((ZMod.natCast_eq_zero_iff m s).mp hq)

theorem kill_coarse {n : ℕ} [NeZero n] {T : AddSubgroup (ZMod n × ZMod s)}
    (ht : (1,1) ∈ T) (x : (ZMod n × ZMod s) ⧸ T) : n • x = 0 := by
  obtain ⟨⟨a,b⟩,rfl⟩ := QuotientAddGroup.mk'_surjective T x
  rw [← map_nsmul,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  have h := T.nsmul_mem (T.nsmul_mem ht b.val) n
  simpa only [Prod.smul_mk,nsmul_eq_mul,ZMod.natCast_self,zero_mul,mul_one,
    ZMod.natCast_zmod_val] using h

theorem three_generator :
    ((1,1) : Board (ZMod 3) s) ∈ generated three.lists univ := by
  let T := generated (three.lists (s:=s)) univ
  suffices h : ((-1,-1) : Board (ZMod 3) s) ∈ T by
    simpa using T.neg_mem h
  apply AddSubgroup.subset_closure (k:={x | ∃ j ∈ univ, x ∈ three.lists j})
  refine ⟨(1,0),mem_univ _,mem_insert.mpr (Or.inr (mem_singleton.mpr ?_))⟩
  apply Prod.ext
  · change (-1 : ZMod 3) = 0 - 1
    decide
  · change (-1 : ZMod s) = -((threeDigit 1 : ℤ) : ZMod s)
    rw [show threeDigit 1 = 1 by decide]
    simp

theorem four_generator :
    ((1,1) : Board (ZMod 4) s) ∈ generated four.lists univ := by
  apply AddSubgroup.subset_closure (k:={x | ∃ j ∈ univ, x ∈ four.lists j})
  refine ⟨(1,0),mem_univ _,mem_insert.mpr (Or.inr (mem_singleton.mpr ?_))⟩
  apply Prod.ext
  · change (1 : ZMod 4) = 2 - b4 1
    decide
  · change (1 : ZMod s) = -((fourDigit 1 : ℤ) : ZMod s)
    rw [show fourDigit 1 = -1 by decide]
    simp

theorem excludes_full_three (_hs : 2 ≤ s) (he : Even s) :
    ¬ Nonempty (whole (three.base (s:=s) Prod.snd) three.lists (three.deleted Prod.snd) ≃+
      ℤ × ℤ × (Board (ZMod 3) s ⧸ generated three.lists univ)) := by
  rintro ⟨e⟩
  obtain ⟨a⟩ := actual_three s
  have nd : ¬ s ∣ 3 := fun h =>
    (by decide : ¬ 2 ∣ 3) (dvd_trans (even_iff_two_dvd.mp he) h)
  exact not_equiv 3 nd (kill_coarse three_generator) ⟨a.symm.trans e⟩

theorem excludes_full_four (hs : 5 ≤ s) :
    ¬ Nonempty (whole (four.base (s:=s) change4) four.lists (four.deleted change4) ≃+
      ℤ × ℤ × (Board (ZMod 4) s ⧸ generated four.lists univ)) := by
  rintro ⟨e⟩
  obtain ⟨a⟩ := actual_four s
  have nd : ¬s ∣ 4 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 4) h;omega
  exact not_equiv 4 nd (kill_coarse four_generator) ⟨a.symm.trans e⟩

end Primrose.SignedPart.Lift
