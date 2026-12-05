import Mathlib

/-!
# A064337: Minimal prime numbers with increasing prime differences.

Source: https://oeis.org/A064337
Credit: @jsnider3

Bill McEachen, Apr 04 2024:
Conjecture: a(n) ~ K*n^2*log(n).

Conventions:
* Internally index i represents OEIS n = i+1, including a(1) = 2.
* primeAt indexes primes from zero like Nat.nth Nat.Prime. The lower bound for the next
  sequence term is inclusive.
* The asymptotic uses a real natural logarithm and a positive real constant K.
-/

namespace OMA.S_oeis_a064337

/-- Least prime at least the given lower bound. -/
def primeAtLeast (n : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes n)

/-- Zero-based prime enumeration, starting with 2. -/
def primeAt : ℕ → ℕ
  | 0 => 2
  | i + 1 => primeAtLeast (primeAt i + 1)

def term : ℕ → ℕ
  | 0 => 2
  | i + 1 => primeAtLeast (term i + primeAt i)

theorem main : ∃ K : ℝ, 0 < K ∧
    Filter.Tendsto (fun i : ℕ =>
      (term i : ℝ) / (K * ((i : ℝ) + 1) ^ 2 * Real.log ((i : ℝ) + 1)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a064337
