import Mathlib

/-!
# A055496: The least prime strictly above twice the preceding term

Source: https://oeis.org/A055496
Credit: @jsnider3

Thomas Ordowski, Apr 05 2015:
`Conjecture: lim_{n->infinity} a(n)/A006992(n) = 5.1648264...`

Conventions:
* Both sequences have offset 1 and first term 2. Index n in `upper` and `lower`
  represents OEIS index n + 1, so the quotient pairs terms with the same OEIS index.
* A055496 takes the least prime strictly above twice the previous term. A006992
  takes the greatest prime strictly below twice its own previous term.
* The quotient and limit are real. The displayed decimal prefix specifies the
  half-open interval [5.1648264, 5.1648265).
-/

namespace OMA.S_oeis_a055496

/-- The least prime strictly greater than m. -/
def nextPrime (m : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (m + 1))

def upper : ℕ → ℕ
  | 0 => 2
  | n + 1 => nextPrime (2 * upper n)

def lower : ℕ → ℕ
  | 0 => 2
  | n + 1 => ((Finset.range (2 * lower n)).filter Nat.Prime).sup id

theorem main :
    ∃ c : ℝ, 5.1648264 ≤ c ∧ c < 5.1648265 ∧
      Filter.Tendsto (fun n : ℕ => (upper n : ℝ) / lower n) Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a055496
