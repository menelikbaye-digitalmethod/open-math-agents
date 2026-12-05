import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.LocalExtr

/-!
# Sufficient condition for the unique solvability of Dirichlet problem of Hamilton-Jacobi equation

Source: https://mathoverflow.net/questions/243233 (kenneth, 2016).
Credit: @yhay81

The question asks for sufficient conditions for unique solvability, in the viscosity sense, of
Dirichlet problems for equations `inf_a {b(a) Du + ½ tr(A(a) D²u)} + f = 0`. Its example [ex2]
states: `u(x) = 1 - e^{-1+|x|}` is the solution of
`- inf_{b ∈ [-1,1]} b u' + u - 1 = 0` on `(-1, 1)` with `u(±1) = 0`.

Stated here: that `u` is a viscosity solution of this Dirichlet problem (Crandall–Ishii–Lions,
with `F(x, r, p) = - inf_{b ∈ [-1,1]} b p + r - 1`): `u` is continuous on `[-1, 1]`, vanishes at
`±1`, and for every `x ∈ (-1, 1)` and every test function `φ` differentiable at `x`,
`F(u x, φ' x) ≤ 0` when `u - φ` has a local maximum at `x` (subsolution) and `F(u x, φ' x) ≥ 0`
when `u - φ` has a local minimum at `x` (supersolution). Allowing every `φ` differentiable at
`x` (instead of only `C¹` or smooth ones) makes the statement stronger.

Not stated here: the comparison principle and the uniqueness the question deduces from it, the
examples [ex1] and [ex3], and the general question about sufficient conditions.
-/

namespace OMA.S_mo_243233

/-- The proposed solution `u(x) = 1 - e^{-1+|x|}`. -/
noncomputable def u (x : ℝ) : ℝ := 1 - Real.exp (-1 + |x|)

/-- `F(r, p) = - inf_{b ∈ [-1,1]} b p + r - 1`. -/
noncomputable def F (r p : ℝ) : ℝ := -sInf ((fun b => b * p) '' Set.Icc (-1) 1) + r - 1

/-- `u` is a viscosity solution of `F(u, u') = 0` on `(-1, 1)` with `u(±1) = 0`. -/
theorem main :
    ContinuousOn u (Set.Icc (-1) 1) ∧ u 1 = 0 ∧ u (-1) = 0 ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
        IsLocalMax (fun y => u y - φ y) x → F (u x) (deriv φ x) ≤ 0) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
        IsLocalMin (fun y => u y - φ y) x → 0 ≤ F (u x) (deriv φ x)) := by
  sorry

end OMA.S_mo_243233
