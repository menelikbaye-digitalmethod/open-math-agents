import Mathlib

/-!
# OEIS A141399: k such that the primes dividing k(k+1) are consecutive primes

Source: https://oeis.org/A141399
Credit: Sudharsan Rajendiran

A141399 lists the positive integers k such that the distinct primes dividing k or k+1 form a set
of consecutive primes (necessarily starting at 2). Ken Clements (Aug 06 2026) observes that a term
k with omega(k(k+1)) = r satisfies A118478(r) <= k <= A002072(r), where
- A118478(r) is the least positive m such that the primorial p(1) p(2) ... p(r) divides m(m+1),
- A002072(r) is the largest m such that both m and m+1 are p(r)-smooth (no prime factor > p(r)),
and conjectures: A118478(r) > A002072(r) for every r > 13 (which, with an exhaustive search for
smaller r, would imply that the sequence has no further terms).

We state the conjecture without naming the extreme values: for every r > 13, every positive m
with m and m+1 both p(r)-smooth is smaller than every positive j with primorial(r) dividing
j(j+1). This is equivalent to A118478(r) > A002072(r) (both sets are nonempty; the first is
finite by Stormer's theorem).

Conventions: p(r) = Nat.nth Nat.Prime (r - 1) is the r-th prime; primorial(r) is the product of
the first r primes.
-/

namespace OMA.S_oeis_a141399

/-- The product of the first r primes (A002110(r)). -/
noncomputable def primorial (r : ℕ) : ℕ := ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i

/-- m is p(r)-smooth: no prime factor exceeds the r-th prime. -/
def Smooth (r m : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ m → q ≤ Nat.nth Nat.Prime (r - 1)

theorem main :
    ∀ r : ℕ, 13 < r → ∀ m j : ℕ, 1 ≤ m → Smooth r m → Smooth r (m + 1) →
      1 ≤ j → primorial r ∣ j * (j + 1) → m < j := by
  sorry

end OMA.S_oeis_a141399
