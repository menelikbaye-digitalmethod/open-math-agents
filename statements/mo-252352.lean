import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic

/-!
# Extracting the "positive" part of a polynomial

Source: https://mathoverflow.net/questions/252352
Credit: @yhay81

The question opens with a claim: let `p` be an even polynomial of degree `2n` such that all its
roots are real; hence it can be written as `p(x) = q(x) q(-x)`, where `q` is a polynomial of
degree `n` with all roots non-negative. It then asks how to find `q` from `p`.

That opening claim is stated here, for real polynomials with `n ≥ 1`: `p` is even
(`p(-x) = p(x)`), has degree `2n`, and all its roots are real (it has `2n` real roots counted
with multiplicity); the conclusion is that `p = q(x) q(-x)` for a real polynomial `q` of degree
`n` whose real roots are all non-negative.

Not stated here: the question itself (how to compute `q` from the coefficients of `p`, the
relation with the inverse Graeffe transform).
-/

namespace OMA.S_mo_252352

open Polynomial

/-- An even real polynomial of degree `2n ≥ 2` with only real roots is `q(x) q(-x)` for some
`q` of degree `n` with non-negative roots. -/
theorem main :
    ∀ (n : ℕ) (p : ℝ[X]), 0 < n → p.natDegree = 2 * n → p.comp (-X) = p →
      p.roots.card = p.natDegree →
        ∃ q : ℝ[X], q.natDegree = n ∧ (∀ x ∈ q.roots, 0 ≤ x) ∧ p = q * q.comp (-X) := by
  sorry

end OMA.S_mo_252352
