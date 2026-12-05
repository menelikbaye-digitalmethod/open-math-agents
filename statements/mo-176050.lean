import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Order.Interval.Set.Defs

/-!
# Commutator with Dirichlet Laplacian

Source: https://mathoverflow.net/questions/176050 (asked in July 2014).
Credit: @yhay81

The question asks whether `T = √(-Δ)` for the Dirichlet Laplacian satisfies the Leibniz rule
`T(uv) = u T(v) + v T(u)`. A comment on the question answers that the identity would imply
that a product of eigenfunctions is an eigenfunction, "which is clearly false (say
`M = (0,1)`)".

Stated here: that remark for `M = (0,1)`: there are Dirichlet eigenfunctions `u`, `v` of the
Laplacian `d²/dx²` on `(0,1)` whose product `u v` is not a Dirichlet eigenfunction. A Dirichlet
eigenfunction here is a `C²` function `u : ℝ → ℝ` with `u 0 = 0`, `u 1 = 0`, not identically
zero on `(0,1)`, such that `u'' = λ u` on `(0,1)` for some real `λ`.

Not stated here: the Leibniz rule itself, the commutator estimates, the identity
`[u, [v, T]] = 0`, and the answer's remarks on pseudodifferential operators.
-/

namespace OMA.S_mo_176050

/-- `u` is a Dirichlet eigenfunction of `d²/dx²` on `(0,1)`. -/
def IsDirichletEigenfunction (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ u 0 = 0 ∧ u 1 = 0 ∧ (∃ x ∈ Set.Ioo (0 : ℝ) 1, u x ≠ 0) ∧
    ∃ μ : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv u) x = μ * u x

/-- On `(0,1)`, a product of two Dirichlet eigenfunctions need not be one. -/
theorem main :
    ∃ u v : ℝ → ℝ, IsDirichletEigenfunction u ∧ IsDirichletEigenfunction v ∧
      ¬ IsDirichletEigenfunction (fun x => u x * v x) := by
  sorry

end OMA.S_mo_176050
