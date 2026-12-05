import Mathlib

/-!
# OEIS A293011: decimal digit sum equal to n times the binary weight

Source: https://oeis.org/A293011 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(n) is the smallest positive k such that f(k) = n*g(k) where
f = A007953 and g = A000120, or 0 if no such k exists (offset 1).

Conjecture (in the entry): a(n) > 0 for all n >= 1.

Formalization notes:
* A007953(k) is the sum of the decimal digits of k, `(Nat.digits 10 k).sum`.
* A000120(k) is the number of 1's in the binary expansion of k,
  `(Nat.digits 2 k).sum`.
* a(n) > 0 means some positive k has f(k) = n * g(k).
-/

namespace OMA.S_oeis_a293011

/-- For every n ≥ 1 some positive k has decimal digit sum n times its binary weight. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 0 < k ∧ (Nat.digits 10 k).sum = n * (Nat.digits 2 k).sum := by
  sorry

end OMA.S_oeis_a293011
