import OMAStatements.S_mo_217937
import Mathlib
open scoped TensorProduct
open OMA.S_mo_217937
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] {ι : Type} [Fintype ι]
private def coord (b : Module.Basis ι F E) (i : ι) (X : Type) [AddCommGroup X] [Module F X] : E ⊗[F] X →ₗ[F] X :=
  (TensorProduct.lid F X).toLinearMap.comp ((b.coord i).rTensor X)
private theorem coord_pure (b : Module.Basis ι F E) (i : ι) {X : Type} [AddCommGroup X] [Module F X] (e : E) (x : X) : coord b i X (e ⊗ₜ[F] x) = b.repr e i • x := by simp [coord]
private theorem expand (b : Module.Basis ι F E) {X : Type} [AddCommGroup X] [Module F X] (z : E ⊗[F] X) : (∑ i, b i ⊗ₜ[F] coord b i X z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul e x => simp only [coord_pure, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.sum_repr]
  | add x y hx hy => simp [TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]
private theorem natural (b : Module.Basis ι F E) (i : ι) {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y] (h : X →ₗ[F] Y) (z : E ⊗[F] X) : coord b i Y (h.lTensor E z) = h (coord b i X z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul e x => simp [coord_pure]
  | add x y hx hy => simp [hx, hy]
theorem OMA.solution : type_of% @OMA.S_mo_217937.main := by
  intro F E G V W _ _ _ _ _ _ _ _ _ ρ σ f hf
  classical
  let b := Module.finBasis F E
  let h := (LinearMap.liftBaseChangeEquiv E).symm f
  have he (v : V) : h v = f (1 ⊗ₜ[F] v) := rfl
  let c (i : Fin (Module.finrank F E)) : homSpace ρ σ := ⟨(coord b i W).comp h, by
    intro g v
    change coord b i W (h (ρ g v)) = σ g (coord b i W (h v))
    rw [← natural, he, he]
    have hfg := hf g (1 ⊗ₜ[F] v)
    rw [LinearMap.baseChange_tmul] at hfg
    change coord b i W (f (1 ⊗ₜ[F] (ρ g) v)) =
      coord b i W ((LinearMap.baseChange E (σ g)) (f (1 ⊗ₜ[F] v)))
    rw [hfg]⟩
  refine ⟨∑ i, b i ⊗ₜ[F] c i, ?_, ?_⟩
  · intro v
    simpa [map_sum, c, evalAt, he] using expand b (h v)
  · intro z hz
    rw [← expand b z]
    congr 1
    funext i
    congr 1
    apply Subtype.ext
    ext v
    exact (natural b i (evalAt ρ σ v) z).symm.trans (congrArg (coord b i W) (hz v))
