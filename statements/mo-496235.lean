import Mathlib

/-! # Inverse of a fourth order tensor and derivative of a tensor with respect to another using spectral decomposition

Source: https://mathoverflow.net/questions/496235

`E` is the strain space (in particular it may be the symmetric tensors, not the full matrix space). `A` is the derivative of the change of strain coordinates from C to H. Given its orthonormal spectral decomposition and the differentiable reverse change of coordinates `C`, we compute its two-sided inverse, the derivative of `C`, and the spatial tangent acting on an arbitrary strain increment. `J` and `σ` here are expressed in the C coordinates.
-/
namespace OMA.S_mo_496235

theorem main : ∀ {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A : E →L[ℝ] E) (μ : ι → ℝ) (hμ : ∀ i, μ i ≠ 0)
    (he : ∀ i, A (b i) = μ i • b i)
    (H C : E → E) (h : E) (hH : HasFDerivAt H A (C h))
    (hC : DifferentiableAt ℝ C h) (hinv : H ∘ C =ᶠ[nhds h] id)
    (J : E → ℝ) (σ : E → V) (hJ : DifferentiableAt ℝ J (C h))
    (hσ : DifferentiableAt ℝ σ (C h)) (hpos : 0 < J (C h)),
    let B := fun v : E => ∑ i, (μ i)⁻¹ • (inner ℝ (b i) v • b i)
    (∀ v, A (B v) = v ∧ B (A v) = v) ∧
    (∀ v, fderiv ℝ C h v = B v) ∧
    (∀ v, (J (C h))⁻¹ • fderiv ℝ (fun y => J (C y) • σ (C y)) h v =
      fderiv ℝ σ (C h) (B v) + ((fderiv ℝ J (C h) (B v)) / J (C h)) • σ (C h)) := by sorry

end OMA.S_mo_496235
