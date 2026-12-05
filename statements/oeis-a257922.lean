import Mathlib

/-!
# A257922: Practical numbers m with m-1 and m+1 both prime, and prime(m)-1 and prime(m)+1 both practical.

Source: https://oeis.org/A257922
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A257922 (Zhi-Wei Sun, Jul 12 2015): Conjecture: The
sequence contains infinitely many terms.

Conventions:
* The sequence has offset 1 (data 4, 522, 1932, 5100, 6132, 6552, 8220, 18312, 18540, 22110,
  29568, 45342, ...).
* A positive integer m is practical (A005153) if every natural number k <= sigma(m) is a sum of
  distinct divisors of m; this is the helper `Practical`, where sigma(m) is the sum over
  `Nat.divisors m` and a sum of distinct divisors is the sum over a subset of `Nat.divisors m`. 0
  is not practical.
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a257922

/-- m is a practical number (A005153): m > 0 and every k <= sigma(m) is a sum of distinct
divisors of m. -/
def Practical (m : ℕ) : Prop :=
  0 < m ∧ ∀ k : ℕ, k ≤ ∑ d ∈ m.divisors, d → ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- m is a term of A257922. -/
def T (m : ℕ) : Prop :=
  Practical m ∧ (m - 1).Prime ∧ (m + 1).Prime ∧ Practical (pr m - 1) ∧ Practical (pr m + 1)

/-- The conjecture recorded in A257922. -/
theorem main : Set.Infinite {m : ℕ | T m} := by
  sorry

end OMA.S_oeis_a257922
