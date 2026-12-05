import Mathlib

/-!
# Solving x^k + y^k + z^k = w^k non-trivially in strictly positive integers

Source: https://mathoverflow.net/questions/416024
Credit: @zarnab222-dev

The source considers x^k + y^k + z^k = w^k, lists positive solutions for k = 2, 3, 4 and asks:
for k = 3, 4 does the equation have an infinite number of strictly positive non-trivial solutions?
This states the case k = 3 only, with the answer yes, in the primitive form: infinitely many
quadruples of positive integers (x, y, z, w) with no common prime factor of all four
(gcd(gcd(x, y), gcd(z, w)) = 1) satisfy x^3 + y^3 + z^3 = w^3. Primitivity rules out the trivial
infinite family of multiples of one solution. For positive integers the non-triviality conditions of
the source (x not equal to -y, x not equal to w, and so on) hold automatically.
-/

namespace OMA.S_mo_416024

theorem main : Set.Infinite {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2 ∧
    Nat.gcd (Nat.gcd p.1 p.2.1) (Nat.gcd p.2.2.1 p.2.2.2) = 1 ∧
    p.1 ^ 3 + p.2.1 ^ 3 + p.2.2.1 ^ 3 = p.2.2.2 ^ 3} := by
  sorry

end OMA.S_mo_416024
