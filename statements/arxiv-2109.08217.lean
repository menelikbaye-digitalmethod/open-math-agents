import Mathlib

/-!
# Conserved quantity and linearisation of the recurrence x_{n+2} x_n = x_{n+1}^2 + 1

Source: https://arxiv.org/abs/2109.08217 (Andrew N. W. Hone, *Growth of Mahler measure and algebraic
entropy of dynamics with the Laurent property*, Section 2, case r = 2, the conserved quantity and the
linear relation displayed just before Theorem 2.2)

> In the rest of this section, we focus on the case r=2, which is very special compared with r ≥ 3:
> the dynamics of the map φ defined by x_{n+2}x_n=x_{n+1}^2+1 is integrable, since there is a
> conserved quantity K = x_1/x_2 + x_2/x_1 + 1/(x_1 x_2), φ^*(K)=K, whose level sets are conics,
> and also linearizable, in the sense that the iterates satisfy the linear relation
> x_{n+2} − K x_{n+1} + x_n = 0 on each level set.

What is stated: for the rank 2 recurrence x_{n+2} x_n = x_{n+1}^2 + 1 (the case r = 2 of the paper's
family x_{n+2} x_n = x_{n+1}^r + 1), indexed by n ∈ ℤ as in the paper, with values in an arbitrary field
and all terms nonzero: (1) the quantity K(x_n, x_{n+1}) = x_n/x_{n+1} + x_{n+1}/x_n + 1/(x_n x_{n+1})
is the same for every n (this is φ^*(K) = K, iterated), and (2) every three consecutive terms satisfy
x_{n+2} − K x_{n+1} + x_n = 0 with K = K(x_1, x_2). The paper's setting (x_n Laurent polynomials in
ℤ[x_1^{±1}, x_2^{±1}], all nonzero) is the special case where the field is the field of rational
functions ℚ(x_1, x_2); real or complex orbits with nonzero terms are also covered. Only the case r = 2
is stated; the cases r ≠ 2 (no such conserved quantity) and the Mahler measure results are not stated.

Conventions: the sequence is a function `x : ℤ → F` for a field `F`; `K a b = a / b + b / a + 1 / (a * b)`
uses the field division of `F` (all relevant terms are assumed nonzero, so no division by zero occurs).
-/

namespace OMA.S_arxiv_2109_08217

/-- The conserved quantity `K(a, b) = a/b + b/a + 1/(a b)` of the map
`(x_n, x_{n+1}) ↦ (x_{n+1}, (x_{n+1}^2 + 1)/x_n)`. -/
def K {F : Type*} [Field F] (a b : F) : F := a / b + b / a + 1 / (a * b)

theorem main :
    ∀ (F : Type*) [Field F] (x : ℤ → F), (∀ n, x n ≠ 0) →
      (∀ n, x (n + 2) * x n = x (n + 1) ^ 2 + 1) →
      (∀ n, K (x n) (x (n + 1)) = K (x 1) (x 2)) ∧
      (∀ n, x (n + 2) - K (x 1) (x 2) * x (n + 1) + x n = 0) := by
  sorry

end OMA.S_arxiv_2109_08217
