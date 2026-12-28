module

public import PruneProjection

@[expose] public section

namespace Primrose.Pruning

variable {r : ℕ} {g : T r}

def fibre (g : T r) (b : PairB r → ℝ) : Set (Edge r → ℝ) :=
  {w | w ∈ polytope g ∧ projectB r ℝ w = b}

/-- Relative interior in the actual affine hull, with the subspace topology. -/
def Inside (g : T r) (b : PairB r → ℝ) : Prop :=
  b ∈ projection g ∧ projection g ∈ nhdsWithin b (affineSpan ℝ (projection g) : Set _)

lemma strict_lift (hr : 0 < r) (hg : Valid g) {b : PairB r → ℝ} (hb : Inside g b) :
    ∃ w, UnitMargins (edge g) w ∧ projectB r ℝ w = b ∧ ∀ e, 0 < w e := by
  obtain ⟨x,hx,hp⟩ := real_strict hr hg
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp hb.2
  let d := b - projectB r ℝ x
  let t := ε / (‖d‖ + 1)
  have ht : 0 < t := div_pos hε (by positivity)
  have ht' : t*‖d‖ < ε := by
    have eq : t*(‖d‖+1) = ε := div_mul_cancel₀ ε (by positivity)
    linarith
  have hz : b + t • d ∈ projection g := by
    apply he
    constructor
    · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le]
      exact ht'
    · have h1 := (projection_hull hr hg b).mp (mem_affineSpan ℝ hb.1)
      apply (projection_hull hr hg _).mpr
      rw [map_add,map_smul,show totalB r ℝ d = 0 by
        rw [show d = b - projectB r ℝ x by rfl,map_sub,h1,project_total hx,sub_self],smul_zero,
        add_zero,h1]
  obtain ⟨y,⟨hy,hn⟩,heq⟩ := hz
  have hpos : 0 < 1+t := by linarith
  refine ⟨(1+t)⁻¹ • (y + t • x),?_,?_,?_⟩
  · rw [UnitMargins,map_smul,map_add,map_smul,hy,hx,
      show (1:Node r → ℝ) + t • (1:Node r → ℝ) = (1+t) • (1:Node r → ℝ) by
        rw [add_smul,one_smul],inv_smul_smul₀ hpos.ne']
  · rw [map_smul,map_add,map_smul,heq]
    dsimp only [d]
    rw [smul_sub,add_assoc,sub_add_cancel,← one_smul ℝ b,smul_smul,mul_one,← add_smul,
      inv_smul_smul₀ hpos.ne',one_smul]
  · intro e
    exact mul_pos (inv_pos.mpr hpos) (add_pos_of_nonneg_of_pos (hn e) (mul_pos ht (hp e)))

lemma fibre_kernel (hr : 0 < r) (hg : Valid g) :
    Module.finrank ℝ (LinearMap.ker ((inc ℝ (edge g)).prod (projectB r ℝ))) =
      6*r*r - 2*r + 1 := by
  let A := LinearMap.ker (inc ℝ (edge g))
  let P := projectB r ℝ
  have hd := (P.domRestrict A).finrank_range_add_finrank_ker
  have he : LinearMap.range (P.domRestrict A) = LinearMap.ker (totalB r ℝ) :=
    (LinearMap.range_domRestrict _ _).trans (projected_kernel hr hg)
  have hf : Module.finrank ℝ (LinearMap.ker (P.domRestrict A)) =
      Module.finrank ℝ (A ⊓ LinearMap.ker P : Submodule ℝ (Edge r → ℝ)) := by
    rw [← Submodule.finrank_map_subtype_eq A]
    change Module.finrank ℝ (Submodule.map A.subtype (LinearMap.ker (P.comp A.subtype))) = _
    rw [LinearMap.ker_comp,Submodule.map_comap_subtype]
  rw [he,total_dimension,hf] at hd
  have hx : Module.finrank ℝ A = 6*r*r + 2*r + 2 := (incidence_rank ℝ hr g).2
  rw [LinearMap.ker_prod]
  change Module.finrank ℝ (A ⊓ LinearMap.ker P : Submodule ℝ (Edge r → ℝ)) = _
  have hn : 2*r ≤ 6*r*r := by nlinarith
  omega

theorem fibre_dimension (hr : 0 < r) (hg : Valid g) {b : PairB r → ℝ} (hb : Inside g b) :
    affDim (fibre g b) = 6*r*r - 2*r + 1 := by
  obtain ⟨x,hx,he,hp⟩ := strict_lift hr hg hb
  let F := (inc ℝ (edge g)).prod (projectB r ℝ)
  have h : fibre g b = slice F (1,b) := by
    ext w
    constructor
    · rintro ⟨⟨a,p⟩,h⟩
      exact ⟨Prod.ext a h,p⟩
    · rintro ⟨h,p⟩
      exact ⟨⟨congrArg Prod.fst h,p⟩,congrArg Prod.snd h⟩
  have hw : F x = (1,b) := Prod.ext hx he
  rw [affDim,h,span_slice _ _ hw hp]
  exact fibre_kernel hr hg


end Primrose.Pruning
