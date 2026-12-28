module

public import QuartetCross

@[expose] public section

namespace Primrose.Pruning.QuartetLift
open Finset Quartet

variable {V : Type} [AddCommGroup V] [DecidableEq V] [Fintype V]
variable {a b c d x y z : V}

def fourths (a b c d x y z : V) :=
  univ \ ({x,y,z} ∪ {move x a d,move y b d,move z c d})

def coincidences (a b c d x y z : V) :=
  hit x (move x a d) + hit x (move y b d) + hit x (move z c d) +
  (hit y (move x a d) + hit y (move y b d) + hit y (move z c d)) +
  (hit z (move x a d) + hit z (move y b d) + hit z (move z c d))

lemma fourth_card (p : TripleOK a b c x y z) (d : V) :
    (fourths a b c d x y z).card + 6 = Fintype.card V + coincidences a b c d x y z := by
  obtain ⟨⟨xy,xy'⟩,⟨xz,xz'⟩,⟨yz,yz'⟩⟩ := p
  have ab : move x a d ≠ move y b d := fun h => xy' (add_right_cancel h)
  have ac : move x a d ≠ move z c d := fun h => xz' (add_right_cancel h)
  have bc : move y b d ≠ move z c d := fun h => yz' (add_right_cancel h)
  have e := inclusion ({x,y,z} : Finset V) {move x a d,move y b d,move z c d}
  simpa [fourths,coincidences,xy,xz,yz,ab,ac,bc,add_assoc] using e

lemma extend_count (h : Binary V) (a b c d : V) :
    (histories a b c d).card = stat a b c (fun x y z => (fourths a b c d x y z).card) := by
  classical
  rw [show (histories a b c d).card = ∑ _ ∈ histories a b c d, (1:ℕ) by simp]
  simp only [histories,stat,triples,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  by_cases hp : TripleOK a b c x y z
  · have eq : fourths a b c d x y z = univ.filter (fun w =>
        PairOK a d x w ∧ PairOK b d y w ∧ PairOK c d z w) := by
      ext w
      simp [fourths,acts h]
      tauto
    rw [ite_eq_left hp,show (fourths a b c d x y z).card =
      ∑ _ ∈ fourths a b c d x y z, (1:ℕ) by simp,eq,sum_filter]
    simp only [FourOK,hp,true_and]
  · simp [FourOK,hp]

lemma raw_count (h : Binary V) (hs : Distinct a b c) (d : V) :
    (histories a b c d).card + 6*threeCount (Fintype.card V) =
    Fintype.card V * threeCount (Fintype.card V) + stat a b c (coincidences a b c d) := by
  rw [extend_count h,← count_three h hs]
  have he := sum_congr (s₁:=triples a b c) rfl
    (fun p hp => fourth_card ((mem_tri ..).mp hp) d)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at he
  rw [mul_comm 6,mul_comm (Fintype.card V)]
  exact he

omit [DecidableEq V] in
lemma stat_plus (a b c : V) (f g : V → V → V → ℕ) :
    stat a b c (fun x y z => f x y z + g x y z) = stat a b c f + stat a b c g := by
  simp only [stat,sum_add_distrib]

def diag (a d : V) := if a = d then threeCount (Fintype.card V) else 0

lemma diag_count (h : Binary V) (hs : Distinct a b c) (d e : V) (f : V → V → V → V) :
    stat a b c (fun x y z => hit (f x y z) (move (f x y z) e d)) = diag e d := by
  unfold stat hit diag
  simp only [mov_self h,sum_const,count_three h hs,smul_eq_mul]
  split <;> simp

lemma overlap_count (h : Binary V) (hs : Distinct a b c) (d : V) :
    stat a b c (coincidences a b c d) =
     diag a d + diag b d + diag c d +
      (fee a b c d + fee a c b d + fee b a c d +
       fee b c a d + fee c a b d + fee c b a d) := by
  obtain ⟨ab,ac,bc⟩ := hs
  have xy := off_diagonal h (show Distinct a b c from ⟨ab,ac,bc⟩) d
  have xz := (swapped' a b c (cross a c b d)).trans
    (off_diagonal h ⟨ac,ab,bc.symm⟩ d)
  have yx := (swapped a b c (cross b a c d)).trans
    (off_diagonal h ⟨ab.symm,bc,ac⟩ d)
  have yz := (swapped a b c (fun x y z => cross b c a d x z y)).trans
    ((swapped' b a c (cross b c a d)).trans (off_diagonal h ⟨bc,ab.symm,ac.symm⟩ d))
  have zx := (swapped' a b c (fun x y z => cross c a b d y x z)).trans
    ((swapped a c b (cross c a b d)).trans (off_diagonal h ⟨ac.symm,bc.symm,ab⟩ d))
  have zy := (swapped a b c (fun x y z => cross c b a d z x y)).trans
    ((swapped' b a c (fun x y z => cross c b a d y x z)).trans
      ((swapped b c a (cross c b a d)).trans (off_diagonal h ⟨bc.symm,ac.symm,ab.symm⟩ d)))
  have hs : Distinct a b c := ⟨ab,ac,bc⟩
  have xx := diag_count h hs d a (fun x _ _ => x)
  have yy := diag_count h hs d b (fun _ y _ => y)
  have zz := diag_count h hs d c (fun _ _ z => z)
  change stat a b c (fun x y _ => hit x (move y b d)) = _ at xy
  simp only [cross] at xz yx yz zx zy
  unfold coincidences
  simp only [stat_plus,xx,yy,zz,xy,xz,yx,yz,zx,zy]
  ac_rfl
def category (a b c d : V) :=
  if a=d ∨ b=d ∨ c=d then 2 else if a+b+c+d=0 then 1 else 0

def correction (m k : ℕ) :=
  if k == 2 then threeCount m + 2*m*(m-3) else 6*m*(m-4+k)

lemma correction_count (h : Binary V) (hs : Distinct a b c) (d : V) :
    stat a b c (coincidences a b c d) = correction (Fintype.card V) (category a b c d) := by
  have hm := room h hs
  rw [overlap_count h hs]
  obtain ⟨ab,ac,bc⟩ := hs
  by_cases ht : a=d ∨ b=d ∨ c=d
  · rcases ht with rfl|rfl|rfl <;>
      simp [diag,fee,correction,category,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc] <;> ring
  · simp only [not_or] at ht
    obtain ⟨ha,hb,hc⟩ := ht
    have h₁ : a+c+b+d = a+b+c+d := by ac_rfl
    have h₂ : b+a+c+d = a+b+c+d := by ac_rfl
    have h₃ : b+c+a+d = a+b+c+d := by ac_rfl
    have h₄ : c+a+b+d = a+b+c+d := by ac_rfl
    have h₅ : c+b+a+d = a+b+c+d := by ac_rfl
    by_cases he : a+b+c+d=0 <;>
      simp [diag,fee,correction,category,ha,hb,hc,h₁,h₂,h₃,h₄,h₅,he,
        show Fintype.card V-4+1 = Fintype.card V-3 by omega] <;> ring

/-- Valid even at m=4, where natural subtraction m-6 would truncate. -/
theorem general_identity (h : Binary V) (hs : Distinct a b c) (d : V) :
    (histories a b c d).card + 6*threeCount (Fintype.card V) =
    Fintype.card V * threeCount (Fintype.card V) +
      correction (Fintype.card V) (category a b c d) := by
  rw [raw_count h hs,correction_count h hs]

theorem count_four (h : Binary V) (hs : Distinct a b c) (d : V)
    (hm : 6 ≤ Fintype.card V) :
    (histories a b c d).card = fourCount (Fintype.card V) (category a b c d) := by
  have he := general_identity h hs d
  have hl := Nat.mul_le_mul_right (threeCount (Fintype.card V)) hm
  change _ = (Fintype.card V-6)*threeCount (Fintype.card V) + correction _ _
  rw [Nat.sub_mul]
  omega



end Primrose.Pruning.QuartetLift
