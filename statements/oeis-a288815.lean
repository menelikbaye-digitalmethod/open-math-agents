import Mathlib

/-!
# The primorial paired Jacobsthal bound

Mario Ziller and John F. Morack, *Divisibility in paired progressions, Goldbach's conjecture,
and the infinitude of prime pairs* (2017), Definitions 2.1–2.2 and Conjecture 6.
The paired progression starting after (a,b) consists of (a+q,b+q) with 1 ≤ q ≤ m.
The conjecture bounds the least length m that works simultaneously for all starts of even
difference. The strict bound on q below expresses exactly this uniform bound.

Sources: https://arxiv.org/abs/1706.00317 and https://oeis.org/A288815
Credit: @rautej1
-/

namespace OMA.S_oeis_a288815

/-- Product of the first n primes, with prime 2 at index zero. -/
noncomputable def firstPrimesProduct (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- Ziller–Morack's Conjecture 6, in its equivalent formulation for every starting pair. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∀ a b : ℤ, 2 ∣ b - a →
    let p := Nat.nth Nat.Prime (n - 1)
    ∃ q : ℕ, 0 < q ∧ q < p^2 - p ∧
      (a + (q : ℤ)).natAbs.Coprime (firstPrimesProduct n) ∧
      (b + (q : ℤ)).natAbs.Coprime (firstPrimesProduct n) := by
  sorry

end OMA.S_oeis_a288815
