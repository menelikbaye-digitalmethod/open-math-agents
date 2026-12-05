import Mathlib

/-!
# OEIS A138349: Moment sequence of tr(A) in USp(4).

Source: https://oeis.org/A138349

OEIS: "Under a generalized Sato-Tate conjecture, this is the moment sequence of the
distribution of scaled Frobenius traces a_p/sqrt(p) (as p varies), for almost all genus 2
curves."

Conjecture: a(2n+1) = 0 and a(2n) = C(n) C(n+2) - C(n+1)^2 with C the Catalan numbers,
where the sequence is defined through central binomial coefficients.
-/

namespace OMA.S_oeis_a138349

/-- The terms of A138349, via central binomial coefficients. -/
def a (n : ℕ) : ℕ :=
  if n % 2 = 0 then
    (n / 2).centralBinom / (n / 2 + 1) * ((n / 2 + 2).centralBinom / (n / 2 + 3))
      - ((n / 2 + 1).centralBinom / (n / 2 + 2)) ^ 2
  else 0

theorem main : ∀ n : ℕ, a (2 * n + 1) = 0 ∧
    a (2 * n) = catalan n * catalan (n + 2) - catalan (n + 1) ^ 2 := by
  sorry

end OMA.S_oeis_a138349
