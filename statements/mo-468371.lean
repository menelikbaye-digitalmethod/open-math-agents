import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Simply connectedness of leaves of a foliation on an complex manifold

Source: https://mathoverflow.net/questions/468371
Credit: @yhay81

The question considers two holomorphic vector fields `U`, `V` on `ℂ^2` with
`[U, V] = UV - VU = 0` that span every tangent space, and asks about their leaves. It gives the
example `U = e^y ∂/∂x`, `V = x e^y ∂/∂x - e^{-y} ∂/∂y`, computes a determinant and `UV = VU`,
and concludes "So `U` and `V` satisfies the condition."

That claim about the example is stated here: `U` and `V` commute as operators on holomorphic
functions on `ℂ^2` (`U (V f) = V (U f)` for every complex-differentiable `f`), and they span
every tangent space (the determinant of their coefficient matrix `(e^y, x e^y; 0, -e^{-y})` is
nonzero at every point). The partial derivatives are taken along the coordinate lines, and the
coordinates of a point `p` are `x = p.1`, `y = p.2`.

Not stated here: the question's questions on the leaves of such foliations and their genus.
-/

namespace OMA.S_mo_468371

/-- `∂f/∂x` at `p`. -/
noncomputable def dx (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ := deriv (fun x => f (x, p.2)) p.1

/-- `∂f/∂y` at `p`. -/
noncomputable def dy (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ := deriv (fun y => f (p.1, y)) p.2

/-- `U = e^y ∂/∂x`. -/
noncomputable def U (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ := Complex.exp p.2 * dx f p

/-- `V = x e^y ∂/∂x - e^{-y} ∂/∂y`. -/
noncomputable def V (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  p.1 * Complex.exp p.2 * dx f p - Complex.exp (-p.2) * dy f p

/-- The example's claim: `[U, V] = 0` and `U`, `V` span every tangent space. -/
theorem main :
    (∀ f : ℂ × ℂ → ℂ, Differentiable ℂ f → U (V f) = V (U f)) ∧
      ∀ p : ℂ × ℂ,
        Matrix.det !![Complex.exp p.2, p.1 * Complex.exp p.2; 0, -Complex.exp (-p.2)] ≠ 0 := by
  sorry

end OMA.S_mo_468371
