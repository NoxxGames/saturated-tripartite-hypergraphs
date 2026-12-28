module

public import ChartGroup

@[expose] public section

namespace Primrose.SignedPart.Chart
open Ten Finset

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [AddCommGroup V] {a : I → V} {S : I → Finset V}

def oriented : Margins I V :=
  (∑ i, rowG i) + (∑ j, colG j) - (∑ k, symG k)

omit [DecidableEq I] [DecidableEq V] in
theorem sum_label (m : Fintype.card I = Fintype.card V) (i : I) :
    ((∑ j, rowLabel a S i j : K a S i) : V) = -target a := by
  change (K a S i).subtype (∑ j, rowLabel a S i j) = _
  rw [map_sum]
  change (∑ j, (a j - a i)) = -target a
  rw [sum_sub_distrib,sum_const,card_univ,m,card_nsmul_eq_zero,sub_zero,target,neg_neg]

theorem oriented_image (m : Fintype.card I = Fintype.card V) (i : I) :
    projectAll a S i oriented = (0,0, π a S i (∑ j, rowLabel a S i j)) := by
  have translate : (∑ v : V, mark a S i (v-a i)) = (∑ v : V,mark a S i v) :=
    Equiv.sum_comp (Equiv.subRight (a i)) (mark a S i)
  rw [oriented,map_sub,map_add,map_sum,map_sum,map_sum]
  simp only [projectAll,evaluate_row,evaluate_col,evaluate_sym,sum_add_distrib,translate,
      add_sub_add_right_eq_sub]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [Prod.fst_sum,label,m]
  · simp [Prod.fst_sum,Prod.snd_sum,label]
  · simp [Prod.snd_sum,label,map_sum]

/-- The empty-damage chart formula in §8. The free coordinates are the
reference row and one column generator for each coset of K. The finite
coordinate of the unit is represented by -L. -/
theorem undamaged (m : Fintype.card I = Fintype.card V)
    (hz : ∀ j, 0 ∈ S j) (i : I) :
    Nonempty (whole a S Damage.empty ≃+ Target a S i) ∧
    ((∑ j, rowLabel a S i j : K a S i) : V) = -target a ∧
    projectAll a S i oriented = (0,0, π a S i (∑ j, rowLabel a S i j)) :=
  ⟨whole_equiv hz i Damage.zero_budget.1 (j:=i) (card_pos.mpr ⟨0,hz i⟩),
    sum_label m i, oriented_image m i⟩

end Primrose.SignedPart.Chart
