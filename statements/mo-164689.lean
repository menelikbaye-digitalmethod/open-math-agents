import Mathlib

/-!
# Dirichlet's theorem on primes in progressions

The question asks why one should believe the Elliott-Halberstam conjecture on primes in arithmetic
progressions. Formalized here: the qualitative theorem underneath it: for `q > 0` and `a` coprime to
`q`, there are primes `p ≡ a (mod q)` beyond every bound.

Source: https://mathoverflow.net/questions/164689
-/

namespace OMA.S_mo_164689

theorem main : ∀ q a : ℕ, 0 < q → Nat.Coprime a q → ∀ N : ℕ, ∃ p, N < p ∧ p.Prime ∧ p % q = a % q := by
  sorry

end OMA.S_mo_164689
