import Mathlib

/-!
# OEIS A261061: signed prime sums equal to -1

Source: https://oeis.org/A261061

Credit: @max-otc

a(n) is the number of sign choices c(i) = ±1 for i = 2..2n such that
prime(1) + Σ_{i=2}^{2n} c(i) prime(i) = -1, where c(1) = 1 and prime(1) = 2.
Conjecture (Kotesovec): lim a(n)^(1/n) = 4.
Conventions: offset 1; the theorem takes the limit over n → ∞ with a(n) cast to ℝ.
The sign vector is indexed by i : Fin (2n-1), standing for prime(i+2) = Nat.nth Nat.Prime (i+1).
-/

namespace OMA.S_oeis_a261061

/-- Number of sign vectors c (true = +1, false = -1) for primes 3, 5, ..., prime(2n) with
2 + Σ c_i prime_i = -1. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (2 * n - 1) → Bool)).filter
    (fun c => (2 : ℤ) + ∑ i : Fin (2 * n - 1),
      (if c i then (1 : ℤ) else -1) * (Nat.nth Nat.Prime (i.val + 1) : ℤ) = -1)).card

theorem main : Filter.Tendsto (fun n : ℕ => ((a n : ℝ)) ^ (1 / (n : ℝ))) Filter.atTop (nhds 4) := by
  sorry

end OMA.S_oeis_a261061
