import Mathlib

/-!
# Loss-transformation invariance of the stepsized Newton method

arXiv 2509.25782 (Loss-Transformation Invariance in the Damped Newton Method) asks whether
convexity is truly necessary for Newton-type methods, and answers it through its Theorem 1:
the stepsized Newton method is unaffected by a monotone transformation `L = ϕ ∘ f` of the loss,
apart from a rescaling of the step size. With `g = ∇f(x)`, `H = ∇²f(x)` and the Moore-Penrose
pseudoinverse `†`, if `g` lies in the range of `H`, then

  `x - α H† g = x - α (1 + ϕ''(f x) / ϕ'(f x) * ⟪g, H† g⟫) (∇²L(x))† ∇L(x)`.

The paper states this without nondegeneracy assumptions. The identity needs `ϕ'(f x) ≠ 0` and a
nonzero scaling factor `1 + ϕ''(f x) / ϕ'(f x) * ⟪g, H† g⟫`: for `f x = x^2 / 2` at `x = 1` and
`ϕ t = -exp (-t)`, which is strictly increasing, the scaling factor vanishes, the right side is
`x` and the left side is `x - α`. Both conditions are therefore hypotheses here.

Gradients and Hessians are taken in coordinates on `Fin d → ℝ`. The pseudoinverse is given by
the four Penrose conditions, which determine it uniquely.
-/

namespace OMA.S_arxiv_2509_25782

open Matrix

/-- The gradient of `f` at `x`, in coordinates. -/
noncomputable def grad {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => fderiv ℝ f x (Pi.single i 1)

/-- The Hessian matrix of `f` at `x`: the `i`-th partial derivative of the `j`-th partial. -/
noncomputable def hess {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1)

/-- `X` is the Moore-Penrose pseudoinverse of the real square matrix `A`. -/
def IsPseudoInverse {d : ℕ} (A X : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  A * X * A = A ∧ X * A * X = X ∧ (A * X)ᵀ = A * X ∧ (X * A)ᵀ = X * A

/-- One step of the Newton method on `f` from `x` with step size `α`, where `P` is the
pseudoinverse of the Hessian of `f` at `x`. -/
noncomputable def newtonStep {d : ℕ} (f : (Fin d → ℝ) → ℝ) (P : Matrix (Fin d) (Fin d) ℝ)
    (α : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  x - α • (P *ᵥ grad f x)

/-- Theorem 1 of the paper: the Newton step on `f` with step size `α` equals the Newton step on
the transformed loss `ϕ ∘ f` with step size `α (1 + ϕ''(f x) / ϕ'(f x) * ⟪∇f, (∇²f)† ∇f⟫)`,
whenever `∇f(x)` lies in the range of `∇²f(x)` and the scaling data are nondegenerate. -/
theorem main : ∀ (d : ℕ) (f : (Fin d → ℝ) → ℝ) (ϕ : ℝ → ℝ) (x : Fin d → ℝ) (α : ℝ)
    (P Q : Matrix (Fin d) (Fin d) ℝ),
    ContDiff ℝ 2 f → ContDiff ℝ 2 ϕ →
    (∃ y, hess f x *ᵥ y = grad f x) →
    IsPseudoInverse (hess f x) P → IsPseudoInverse (hess (ϕ ∘ f) x) Q →
    deriv ϕ (f x) ≠ 0 →
    1 + deriv (deriv ϕ) (f x) / deriv ϕ (f x) * (grad f x ⬝ᵥ (P *ᵥ grad f x)) ≠ 0 →
    newtonStep f P α x =
      newtonStep (ϕ ∘ f) Q
        (α * (1 + deriv (deriv ϕ) (f x) / deriv ϕ (f x) * (grad f x ⬝ᵥ (P *ᵥ grad f x)))) x := by
  sorry

end OMA.S_arxiv_2509_25782
