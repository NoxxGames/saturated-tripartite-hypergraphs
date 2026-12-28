module

public import PruneDimension
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace Primrose.Pruning
open Finset

variable {r : ℕ} {g : T r} {K : Type} [CommRing K]

def projectB (r : ℕ) (K : Type) [CommRing K] : (Edge r → K) →ₗ[K] (PairB r → K) where
  toFun w e := w (.inr e)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def totalB (r : ℕ) (K : Type) [CommRing K] : (PairB r → K) →ₗ[K] K where
  toFun b := ∑ e, b e
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp [mul_add,mul_sum]

lemma project_iff (g : T r) (b : PairB r → K) :
    (∃ w, UnitMargins (edge g) w ∧ projectB r K w = b) ↔ Extends g b := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨fun e => w (.inl e),?_⟩
    have he : assemble (projectB r K w) (fun e => w (.inl e)) = w := by
      funext e; cases e <;> rfl
    rwa [he]
  · rintro ⟨u,hu⟩
    exact ⟨_,hu,rfl⟩

lemma project_total {w : Edge r → K} (hw : UnitMargins (edge g) w) :
    totalB r K (projectB r K w) = 1 :=
  B_total ((project_iff _ _).mp ⟨w,hw,rfl⟩)

abbrev Changes (r : ℕ) := LinearMap.ker (totalB r ℤ)

def residue (r : ℕ) : Changes r →+ T r :=
  AddMonoidHom.mk' (fun d => ((subtotal (d.val) : ℤ) : T r))
    (by intros; simp [subtotal,sum_add_distrib])

lemma residue_surj (r : ℕ) : Function.Surjective (residue r) := by
  intro a
  let d : PairB r → ℤ := Pi.single (.inl 0) (a.val:ℤ) - Pi.single (.inr 0) (a.val:ℤ)
  have hd : d ∈ Changes r := by
    change (∑ e, d e) = 0
    simp [d,Pi.single_apply,sum_sub_distrib]
  refine ⟨⟨d,hd⟩,?_⟩
  change ((subtotal d : ℤ) : T r) = a
  simp [d,subtotal,Pi.single_apply]

theorem projection_index (hr : 0 < r) {b : PairB r → ℤ} (hb : Extends g b) :
    (∀ d : Changes r, Extends g (b + d.val) ↔ d ∈ (residue r).ker) ∧
    (residue r).ker.index = 2*r+1 := by
  obtain ⟨ht,hs⟩ := (signed_extension hr g b).mp hb
  constructor
  · intro d
    have hd : (∑ e, d.val e) = 0 := d.property
    rw [signed_extension hr,AddMonoidHom.mem_ker]
    change _ ↔ ((subtotal d.val : ℤ) : T r) = 0
    have ha : subtotal (b + d.val) = subtotal b + subtotal d.val := by
      simp [subtotal,sum_add_distrib]
    simp only [Pi.add_apply,sum_add_distrib,ht,hd,add_zero,ha,Int.cast_add,hs,
      true_and,add_eq_left]
  · rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr (residue_surj r)]
    rw [Nat.card_congr (AddSubgroup.topEquiv : (⊤ : AddSubgroup (T r)) ≃+ T r).toEquiv,Nat.card_eq_fintype_card,ZMod.card]

lemma cycle_real_zero {D : Type} [AddCommGroup D] [Module ℝ D] (χ : T r →+ D) : χ = 0 := by
  apply zero_of_one
  have h : (2*r+1) • χ 1 = 0 := by
    rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]
  rw [← Nat.cast_smul_eq_nsmul ℝ] at h
  exact (smul_eq_zero.mp h).resolve_left (by positivity)

/-- Over the reals only the sum-one condition survives. -/
theorem real_extension (hr : 0 < r) (g : T r) (b : PairB r → ℝ) :
    Extends g b ↔ totalB r ℝ b = 1 := by
  refine ⟨fun h => B_total h,?_⟩
  intro hb
  rw [extends_iff]
  let N := LinearMap.range (inc ℝ (core g))
  let p := fun v => N.mkQ (atom ℝ v)
  obtain ⟨U,V,A,H,χ,h⟩ := normal_form hr g p (range_law _ _ le_rfl)
  rw [cycle_real_zero χ] at h
  have eq : N.mkQ = evalL ℝ p := determined (fun v => by rw [eval_atom])
  have hc (e : PairB r) : cost p (face e) = H - (U+V-A) := by
    rw [h]
    rcases e with y|y
    · exact prices_id ..
    · rw [prices_shift,AddMonoidHom.zero_apply,add_zero]
  apply (Submodule.Quotient.mk_eq_zero N).mp
  change N.mkQ (1 - inc ℝ face b) = 0
  rw [eq,map_sub,eval_inc,unit_expand,map_sum]
  simp only [eval_atom,hc,← sum_smul]
  change (∑ i, p i) - totalB r ℝ b • (H - (U+V-A)) = 0
  rw [h,sum_prices hr,hb,one_smul]
  simp

abbrev projection (g : T r) := projectB r ℝ '' polytope g

lemma projected_kernel (hr : 0 < r) (hg : Valid g) :
    Submodule.map (projectB r ℝ) (LinearMap.ker (inc ℝ (edge g))) = LinearMap.ker (totalB r ℝ) := by
  obtain ⟨x,hx,_⟩ := real_strict hr hg
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    have hh : UnitMargins (edge g) (x+v) := by
      rw [UnitMargins,map_add,LinearMap.mem_ker.mp hv,add_zero,hx]
    have hh' := project_total hh
    rw [map_add,map_add,project_total hx,add_eq_left] at hh'
    exact hh'
  · intro d hd
    have ht : totalB r ℝ (projectB r ℝ x + d) = 1 := by
      rw [map_add,project_total hx,LinearMap.mem_ker.mp hd,add_zero]
    obtain ⟨y,hy,he⟩ := (project_iff _ _).mpr ((real_extension hr g _).mpr ht)
    exact ⟨y-x,by apply LinearMap.mem_ker.mpr; rw [map_sub,hy,hx,sub_self],
      by rw [map_sub,he,add_sub_cancel_left]⟩

lemma projection_span (hr : 0 < r) (hg : Valid g) :
    vectorSpan ℝ (projection g) = LinearMap.ker (totalB r ℝ) := by
  obtain ⟨x,hx,hp⟩ := real_strict hr hg
  have h : x ∈ polytope g := ⟨hx,fun e => (hp e).le⟩
  have hi : projectB r ℝ x ∈ projection g := ⟨x,h,rfl⟩
  rw [← projected_kernel hr hg,← span_polytope hr hg,
    vectorSpan_eq_span_vsub_set_right ℝ hi,vectorSpan_eq_span_vsub_set_right ℝ h,Submodule.map_span]
  congr 1
  rw [projection,Set.image_image,Set.image_image]
  simp only [vsub_eq_sub,map_sub]

lemma total_dimension (r : ℕ) : Module.finrank ℝ (LinearMap.ker (totalB r ℝ)) = 4*r+1 := by
  have h : Function.Surjective (totalB r ℝ) := by
    intro a
    refine ⟨Pi.single (.inl 0) a,?_⟩
    change (∑ i, (Pi.single (.inl 0) a : PairB r → ℝ) i) = a
    simp [Pi.single_apply]
  have hd := (totalB r ℝ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h,finrank_top,Module.finrank_self,Module.finrank_pi,card_B] at hd
  omega

theorem projection_dimension (hr : 0 < r) (hg : Valid g) : affDim (projection g) = 4*r+1 := by
  rw [affDim,projection_span hr hg,total_dimension]

theorem projection_hull (hr : 0 < r) (hg : Valid g) (b : PairB r → ℝ) :
    b ∈ affineSpan ℝ (projection g) ↔ totalB r ℝ b = 1 := by
  obtain ⟨x,hx,hp⟩ := real_strict hr hg
  have hi : projectB r ℝ x ∈ projection g := ⟨x,⟨hx,fun e => (hp e).le⟩,rfl⟩
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (mem_affineSpan ℝ hi),
    direction_affineSpan,projection_span hr hg,LinearMap.mem_ker,vsub_eq_sub,map_sub,
    project_total hx,sub_eq_zero]



end Primrose.Pruning
