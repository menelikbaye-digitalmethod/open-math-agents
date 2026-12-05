import Mathlib

/-!
The question asks whether primes in residue classes can be counted quickly. This file states
Dirichlet's theorem that guarantees there is something to count: for q ≥ 1 and a unit a mod q
there are primes p ≡ a (mod q) beyond every bound n.

Source: https://mathoverflow.net/questions/56144
-/

namespace OMA.S_mo_56144

/-- Dirichlet's theorem on primes in arithmetic progressions. -/
theorem main : ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
    ∀ n : ℕ, ∃ p > n, p.Prime ∧ (p : ZMod q) = a := by
  sorry

end OMA.S_mo_56144
