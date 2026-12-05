import Mathlib

/-!
# Can a local extremum of a function be an asymptotically stable equilibrium of corresponding gradient dynamics?

Source: https://mathoverflow.net/questions/322204
Credit: @faddat

The question considers a smooth function `f : ℝ^d → ℝ`, written `(x, y) ↦ f(x, y)` with
`x ∈ ℝ^{d_x}`, `y ∈ ℝ^{d_y}`, whose Hessian is the block matrix
`H = [[D_xx f, D_yx f], [D_xy f, D_yy f]]`, and the gradient dynamics `ż = w(z)` of the game in
which `x` minimises and `y` maximises `f`, where `w(z) = (-D_x f, D_y f)`, whose Jacobian is
`J = [[-D_xx f, -D_yx f], [D_xy f, D_yy f]]`.  It asks:
Is it possible, that a critical point of `f` is on the one hand a local minimum of `f`, but
simultaneously a locally asymptotically stable equilibrium of the gradient dynamics from above.
Or in other words: Is it possible, that simultaneously `H` is positive definite and all
eigenvalues of `J` have negative real parts at a critical point of `f`?

Formalisation choices.  We formalise the second (in other words) formulation, which is purely
about matrices.  Every real symmetric matrix is the Hessian at a critical point of a smooth
function (a quadratic form), so the Hessian is an arbitrary symmetric block matrix
`H = [[A, B], [Bᵀ, D]]` with `A` of size `m × m` (`m = d_x`), `D` of size `n × n` (`n = d_y`) and
`B` of size `m × n`; then `J = [[-A, -B], [Bᵀ, D]]`.  Both players are present, i.e. `0 < m` and
`0 < n` (for `n = 0` the dynamics is plain gradient descent and the answer is trivially yes).
`Matrix.PosDef` for a real matrix means symmetric and positive definite.  The eigenvalues of `J`
are the elements of the spectrum of `J` regarded as a complex matrix.  The statement below is the
asked possibility, namely that such matrices exist.
-/

namespace OMA.S_mo_322204

/-- There are block sizes `m, n > 0` and a positive definite Hessian `H = [[A, B], [Bᵀ, D]]`
such that all eigenvalues of `J = [[-A, -B], [Bᵀ, D]]` have negative real part. -/
theorem main : ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
    ∃ (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ),
      (Matrix.fromBlocks A B B.transpose D).PosDef ∧
      ∀ μ ∈ spectrum ℂ ((Matrix.fromBlocks (-A) (-B) B.transpose D).map (algebraMap ℝ ℂ)),
        μ.re < 0 := by
  sorry

end OMA.S_mo_322204
