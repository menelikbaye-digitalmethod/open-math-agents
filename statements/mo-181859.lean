import Mathlib

namespace OMA.S_mo_181859

noncomputable section
open scoped Matrix

/-- The sample covariance matrix with the noise variance added to its diagonal. -/
def noisyGram {X : Type*} {T : ℕ} (k : X → X → ℝ) (sample : Fin T → X)
    (variance : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of (fun i j => k (sample i) (sample j)) + variance • 1

/-- The scalar posterior covariance kernel for finitely many noisy observations. -/
def posteriorKernel {X : Type*} {T : ℕ} (k : X → X → ℝ) (sample : Fin T → X)
    (variance : ℝ) (x y : X) : ℝ :=
  k x y - (fun i => k (sample i) x) ⬝ᵥ
    ((noisyGram k sample variance)⁻¹ *ᵥ (fun i => k (sample i) y))

/-- A scalar kernel acts on the real output space by multiplication. -/
def kernelOperators {X : Type*} (k : X → X → ℝ) : Matrix X X (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y => k x y • ContinuousLinearMap.id ℝ ℝ

/-- MathOverflow 181859 asks for the posterior RKHS and its norm under Gaussian
observation noise. The parameter `variance` is the positive noise variance σ².
The source writes `ℝ⁺` for the prior kernel values, which are coerced to reals.
The two RKHSs are compared by their images in the function space.
The identity is the one in Appendix B of Srinivas et al. (2010). -/
theorem main :
    ∀ {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [RKHS ℝ H X ℝ] (prior : X → X → {r : ℝ // 0 < r}),
    let k : X → X → ℝ := fun x y => (prior x y).val
    (∀ x y, RKHS.kernel H x y 1 = k x y) →
    ∀ {T : ℕ} (sample : Fin T → X) (variance : ℝ), 0 < variance →
    ∃ h : (kernelOperators (posteriorKernel k sample variance)).PosSemidef,
      letI : Fact (kernelOperators (posteriorKernel k sample variance)).PosSemidef := ⟨h⟩
      let Hpost := RKHS.OfKernel (kernelOperators (posteriorKernel k sample variance))
      Set.range (fun f : H => (f : X → ℝ)) =
        Set.range (fun g : Hpost => (g : X → ℝ)) ∧
      ∀ (f : H) (g : Hpost), (f : X → ℝ) = (g : X → ℝ) →
        ‖g‖ ^ 2 = ‖f‖ ^ 2 + variance⁻¹ * ∑ i, f (sample i) ^ 2 := by
  sorry

end

end OMA.S_mo_181859
