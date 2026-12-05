import Mathlib

/-!
# The trivial solutions of Lehmer's totient problem

Lehmer's totient problem asks whether a composite `n` can satisfy `φ(n) ∣ n - 1`; the question asks what
a counterexample would imply. Formalized here: the trivial solutions that the problem excludes: every
prime `p` satisfies `φ(p) ∣ p - 1`.

Source: https://mathoverflow.net/questions/368110
-/

namespace OMA.S_mo_368110

theorem main : ∀ p : ℕ, p.Prime → Nat.totient p ∣ p - 1 := by
  sorry

end OMA.S_mo_368110
