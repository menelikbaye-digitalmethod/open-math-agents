import Mathlib

/-!
# Smith normal form of the 2x2 matrix [[p, 0], [x, p]]

Source: https://mathoverflow.net/questions/346123
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question's EDIT considers, for a prime p, the integer matrices `[[p, 0], [x, p]]` and states that
their Smith normal form is `diag(gcd(x, p), p^2 / gcd(x, p))`.

Formalized here: exactly this explicit 2x2 claim, for a prime `p` and every integer `x` (in particular
for `x` in `0..p^2-1`): there are integer matrices `U`, `V` of determinant a unit (invertible over `ℤ`)
with `U * [[p, 0], [x, p]] * V = diag(gcd(x, p), p^2 / gcd(x, p))`.
NOT formalized: the general question about lower-triangular matrices of arbitrary size with given
diagonal modulo `n`, and the closing question about higher dimensions.
-/

namespace OMA.S_mo_346123

theorem main : ∀ (p : ℕ), p.Prime → ∀ x : ℤ,
    ∃ U V : Matrix (Fin 2) (Fin 2) ℤ, IsUnit U.det ∧ IsUnit V.det ∧
      U * !![(p : ℤ), 0; x, (p : ℤ)] * V =
        Matrix.diagonal ![(Int.gcd x p : ℤ), ((p : ℤ) ^ 2) / (Int.gcd x p : ℤ)] := by sorry

end OMA.S_mo_346123
