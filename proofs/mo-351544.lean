import OMAStatements.S_mo_351544
import Mathlib
open OMA.S_mo_351544 TensorProduct
open scoped TensorProduct
universe u
variable {R G V W : Type u} [CommRing R] [Group G] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
private def conj (x : Representation R G W) (a : Representation R G V) : Representation R G (W →ₗ[R] V) where
  toFun g := (LinearMap.llcomp R W V V (a g)).comp (LinearMap.lcomp R V (x g⁻¹))
  map_one' := by ext f w; simp
  map_mul' g h := by ext f w; simp [Module.End.mul_apply]
theorem OMA.solution : type_of% @OMA.S_mo_351544.main := by
  intro R G V W _ _ _ _ _ _ H a x ha M N _ _ _ _ b c q hq s hs hsh f hf
  let Q : (W →ₗ[R] M) →ₗ[R] (W →ₗ[R] N) := LinearMap.llcomp R W M N q
  let S : (W →ₗ[R] N) →ₗ[R] (W →ₗ[R] M) := LinearMap.llcomp R W N M s
  have eQ : EquivMap (conj x b) (conj x c) Q := by intro g k; ext w; exact hq g _
  have eS : ∀ h : H, ∀ k, S (conj x c h k) = conj x b h (S k) := by intro h k; ext w; exact hsh h _
  let F : V →ₗ[R] (W →ₗ[R] N) := TensorProduct.curry f
  have eF : EquivMap a (conj x c) F := by
    intro g v; ext w
    change f (a g v ⊗ₜ[R] w) = c g (f (v ⊗ₜ[R] x g⁻¹ w))
    have e := hf g (v ⊗ₜ[R] x g⁻¹ w)
    simpa [Representation.tprod_apply] using e
  obtain ⟨l, el, hl⟩ := ha _ _ (conj x b) (conj x c) Q eQ S (by intro k; ext w; exact hs _) eS F eF
  refine ⟨TensorProduct.lift l, ?_, ?_⟩
  · intro g z; induction z using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul v w =>
      change TensorProduct.lift l (TensorProduct.map (a g) (x g) (v ⊗ₜ[R] w)) = _
      simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul, el g v]
      change b g (l v (x g⁻¹ (x g w))) = _
      simp
  · intro z; induction z using TensorProduct.induction_on with
    | zero => simp
    | add p r hp hr => simp only [map_add,hp,hr]
    | tmul v w => exact LinearMap.congr_fun (hl v) w
