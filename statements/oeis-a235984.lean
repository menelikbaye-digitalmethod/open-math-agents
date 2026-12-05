import Mathlib

/-!
# A235984: Primes p with f(p), f(f(p)), f(f(f(p))), f(f(f(f(p)))),  f(f(f(f(f(p))))) all prime, where f(n) = prime(n) - n + 1.

Source: https://oeis.org/A235984
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A235984 (Zhi-Wei Sun, Jan 17 2014): By the general
conjecture in A235925, this sequence should have infinitely many terms.

Conventions:
* The sequence has offset 1 (data 2, 3, 501187, 560029, 2076881, 2836003, 2907011, 8254787,
  8822347, 10322189, 11329181, 11354641, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* f(n) = prime(n) - n + 1 (helper `f`; the subtraction is exact for n >= 1 since prime(n) > n);
  `f^[k] p` is the k-fold iterate f(f(...f(p))), so the condition says that p, f(p), ...,
  f(f(f(f(f(p))))) are all prime.
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a235984

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- f(n) = prime(n) - n + 1. -/
noncomputable def f (n : ℕ) : ℕ := pr n - n + 1

/-- p is a term of A235984. -/
def T (p : ℕ) : Prop :=
  ∀ k : ℕ, k ≤ 5 → (f^[k] p).Prime

/-- The conjecture recorded in A235984. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a235984
