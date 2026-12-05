import Mathlib

/-!
The question asks for the complexity of computing gcd(a, b) mod N. This file states the step that
the Euclidean algorithm iterates: gcd(m, n) = gcd(n mod m, m).

Source: https://mathoverflow.net/questions/224874
-/

namespace OMA.S_mo_224874

/-- The Euclidean recursion gcd(m, n) = gcd(n mod m, m). -/
theorem main : ∀ m n : ℕ, Nat.gcd m n = Nat.gcd (n % m) m := by
  sorry

end OMA.S_mo_224874
