import Mathlib

/-!
# Dirichlet's theorem on primes in arithmetic progressions

The question asks what goes wrong in an invariant-theoretic argument for Dirichlet's theorem on primes
in arithmetic progressions. Formalized here: the theorem itself: if `a` is a unit modulo `q`, then for
every `n` there is a prime `p > n` with `p ≡ a (mod q)`.

Source: https://mathoverflow.net/questions/427079
-/

namespace OMA.S_mo_427079

theorem main : ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ n : ℕ, ∃ p > n, p.Prime ∧ (p : ZMod q) = a := by
  sorry

end OMA.S_mo_427079
