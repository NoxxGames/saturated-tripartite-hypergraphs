module

public import PruneCount

@[expose] public section

/-! A concrete free cokernel over every commutative coefficient ring.
Specializing to the integers gives the integral presentation. Specializing
to the reals gives the rank of the actual incidence matrix. -/
namespace Primrose.Pruning
open Finset

variable {r : ℕ} {K : Type} [CommRing K] {W : Type} [AddCommGroup W] [Module K W]

def evalL (K : Type) [CommRing K] [Module K W] (p : Node r → W) :
    (Node r → K) →ₗ[K] W where
  toFun m := ∑ i, m i • p i
  map_add' := by intros; simp [add_smul,sum_add_distrib]
  map_smul' := by intros; simp [mul_smul,smul_sum]

lemma eval_atom (p : Node r → W) (v : Node r) : evalL K p (atom K v) = p v := by
  change (∑ i, atom K v i • p i) = _
  simp only [atom,Pi.single_apply,ite_smul,one_smul,zero_smul,sum_ite_eq',mem_univ,ite_true]

lemma eval_column (p : Node r → W) (d : Triple r) :
    evalL K p (column K d) = cost p d := by
  rw [column,map_add,map_add,eval_atom,eval_atom,eval_atom]
  rfl

lemma eval_inc {E : Type} [Fintype E] (p : Node r → W) (P : E → Triple r) (w : E → K) :
    evalL K p (inc K P w) = ∑ i, w i • cost p (P i) := by
  change evalL K p (∑ i, w i • column K (P i)) = _
  simp only [map_sum,map_smul,eval_column]

lemma determined {f h : (Node r → K) →ₗ[K] W}
    (h₀ : ∀ v, f (atom K v) = h (atom K v)) : f = h := by
  apply LinearMap.ext
  intro m
  rw [expand m]
  simp only [map_sum,map_smul,h₀]

lemma range_law {E : Type} [Fintype E] (P : E → Triple r) (N : Submodule K (Node r → K))
    (h : LinearMap.range (inc K P) ≤ N) (e : E) :
    cost (fun v => N.mkQ (atom K v)) (P e) = 0 := by
  classical
  unfold cost
  rw [← map_add,← map_add]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (h ⟨_,inc_single P e⟩)

theorem present (N : Submodule K (Node r → K)) (p : Node r → W)
    (kill : N ≤ LinearMap.ker (evalL K p))
    (onto : Function.Surjective (evalL K p))
    (factor : ∃ f : W →ₗ[K] ((Node r → K) ⧸ N), ∀ v, N.mkQ (atom K v) = f (p v)) :
    Nonempty (((Node r → K) ⧸ N) ≃ₗ[K] W) := by
  obtain ⟨f,hf⟩ := factor
  have h : N.mkQ = f.comp (evalL K p) :=
    determined (fun v => by rw [LinearMap.comp_apply,eval_atom,hf])
  have he : N = LinearMap.ker (evalL K p) := by
    refine le_antisymm kill ?_
    intro m hm
    rw [← N.ker_mkQ,LinearMap.mem_ker,h,LinearMap.comp_apply,LinearMap.mem_ker.mp hm,map_zero]
  exact ⟨(Submodule.quotEquivOfEq _ _ he).trans ((evalL K p).quotKerEquivOfSurjective onto)⟩

abbrev Free (K : Type) := K × K × K

def f₁ (K : Type) [CommRing K] : Free K := (1,0,0)
def f₂ (K : Type) [CommRing K] : Free K := (0,1,0)
def f₃ (K : Type) [CommRing K] : Free K := (0,0,1)

def scheme (K : Type) [CommRing K] (g : T r) : Node r → Free K :=
  prices g (f₁ K) (f₂ K) (f₃ K) (f₁ K + f₂ K - f₃ K) 0

def unpack (K : Type) [CommRing K] [Module K W] (U V A : W) : Free K →ₗ[K] W where
  toFun m := m.1 • U + m.2.1 • V + m.2.2 • A
  map_add' := by intros; simp [add_smul]; abel
  map_smul' := by intros; simp [mul_smul,smul_add]

lemma map_price {D : Type} [AddCommGroup D] [Module K D] (g : T r) (U V A H : W)
    (χ : T r →+ W) (f : W →ₗ[K] D) (v : Node r) :
    f (prices g U V A H χ v) =
      prices g (f U) (f V) (f A) (f H) (f.toAddMonoidHom.comp χ) v := by
  rcases v with (j|(_|i)) | ((i|y)|(i|z)) <;>
    simp only [prices,map_add,map_sub,map_neg,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe]

lemma unpack_price (g : T r) (U V A : W) (v : Node r) :
    unpack K U V A (scheme K g v) = prices g U V A (U+V-A) 0 v := by
  rw [scheme,map_price]
  simp [f₁,f₂,f₃,unpack,sub_eq_add_neg]

lemma scheme_onto (g : T r) : Function.Surjective (evalL K (scheme K g)) := by
  rintro ⟨u,v,a⟩
  refine ⟨u • atom K (X (ox (some 0))) + v • atom K (Y (ev 0)) +
      a • atom K (Y (od 0)),?_⟩
  simp only [map_add,map_smul,eval_atom,scheme,X,Y,ox,ev,od,prices]
  simp [f₁,f₂,f₃]

abbrev Coker (K : Type) [CommRing K] (g : T r) :=
  (Node r → K) ⧸ LinearMap.range (inc K (edge g))

theorem free_cokernel (K : Type) [CommRing K] (hr : 0 < r) (g : T r) :
    Nonempty (Coker K g ≃ₗ[K] Free K) := by
  apply present _ (scheme K g) _ (scheme_onto g)
  · obtain ⟨U,V,A,h⟩ := (retained_normal_form hr g _).mp (range_law (K:=K) (edge g) _ le_rfl)
    exact ⟨unpack K U V A,fun v => (congrFun h v).trans (unpack_price g U V A v).symm⟩
  · have h := (retained_normal_form hr g (scheme K g)).mpr ⟨_,_,_,rfl⟩
    rintro _ ⟨w,rfl⟩
    rw [LinearMap.mem_ker,eval_inc]
    exact sum_eq_zero fun i _ => by rw [h,smul_zero]

lemma card_node (hr : 0 < r) : Fintype.card (Node r) = 3*(3*r+2) := by
  rw [Fintype.card_sum,card_row hr,Fintype.card_sum,card_side]
  omega

theorem incidence_rank (K : Type) [Field K] (hr : 0 < r) (g : T r) :
    Module.finrank K (LinearMap.range (inc K (edge g))) = 3*(3*r+2) - 3 ∧
    Module.finrank K (LinearMap.ker (inc K (edge g))) = 6*r*r+2*r+2 := by
  obtain ⟨e⟩ := free_cokernel K hr g
  have hq : Module.finrank K (Coker K g) = 3 := by rw [e.finrank_eq]; simp [Free]
  have h₁ := (LinearMap.range (inc K (edge g))).finrank_quotient_add_finrank
  have h₂ := (inc K (edge g)).finrank_range_add_finrank_ker
  unfold Coker at hq
  rw [hq,Module.finrank_pi,card_node hr] at h₁
  rw [Module.finrank_pi,card_edge hr,show (r+1)*(6*r+5) = 6*r*r + 11*r + 5 by ring] at h₂
  omega



end Primrose.Pruning
