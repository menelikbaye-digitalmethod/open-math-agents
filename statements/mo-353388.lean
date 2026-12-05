import Mathlib

/-!
For each prime p, list the positive factor pairs of 3(p²−1), retain pairs
of equal parity, and test the half-difference and half-sum for primality.
This gives all prime triples and includes the solution (5,17,19).
Source: https://mathoverflow.net/q/353388
-/

namespace OMA.S_mo_353388

theorem main : (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
    (3*p^2 + q^2 = r^2 + 3 ↔ ∃ d e : ℕ,
      0 < d ∧ d < e ∧ d*e = 3*(p^2-1) ∧ d%2 = e%2 ∧
      q = (e-d)/2 ∧ r = (e+d)/2)) ∧
    Nat.Prime 5 ∧ Nat.Prime 17 ∧ Nat.Prime 19 ∧ 3*(5:ℕ)^2 + 17^2 = 19^2 + 3 := by sorry

end OMA.S_mo_353388
