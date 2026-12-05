import Mathlib

/-!
# The average power of an integer and a strengthened Fermat Last Theorem

Source: https://mathoverflow.net/questions/403619
Credit: Sudharsan Rajendiran

The average power of a positive integer m is ap(m) = log m / log rad(m), where rad(m) is the
product of the primes dividing m. An abc tuple is a triple (a, b, c) of positive integers with
c = a + b and gcd(a, b) = 1. The asker observes that an effective (exception-free) form of the
abc conjecture would imply that there is no abc tuple with each of a, b, c of average power at
least 4, an enhanced version of Fermat's Last Theorem (equivalently, the set of m with
ap(m) ≥ 4 contains no coprime solution of a + b = c), and remarks that a known abc tuple with
min(ap(a), ap(b), ap(c)) ≈ 3.698 suggests that 4 may be the correct power. We state this
enhanced FLT: no abc tuple has ap(a), ap(b), ap(c) all at least 4.

Conventions: rad(m) is the product of the prime factors of m; ap(1) evaluates to 0 here
(log 1 / log 1 with Lean's convention x / 0 = 0), so a tuple containing 1 never qualifies.
The direction (no such tuple exists) is the one the asker proposes.
-/

namespace OMA.S_mo_403619

/-- The radical of m: the product of the primes dividing m. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- The average power of m: log m / log rad(m). -/
noncomputable def ap (m : ℕ) : ℝ := Real.log m / Real.log (rad m)

theorem main :
    ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.gcd a b = 1 →
      ¬ (4 ≤ ap a ∧ 4 ≤ ap b ∧ 4 ≤ ap c) := by
  sorry

end OMA.S_mo_403619
