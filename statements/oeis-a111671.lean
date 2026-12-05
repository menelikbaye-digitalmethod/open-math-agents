import Mathlib

/-!
# A111671: smallest prime `p > 3` such that `p-1` has a prime factor `> (p-1)^(n/(n+1))`

Source: https://oeis.org/A111671
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A111671(n) (offset 1) is the smallest prime `p > 3` such that `p-1` has a prime factor
`> (p-1)^(n/(n+1))`: 7, 11, 23, 47, 83, 167, 263, 563, 1187, 2063, 4127, ...

Conjectures (OEIS comment): (1) this is a subsequence of the safe primes (A005385);
(2) `lim_{n -> oo} a(n+1)/a(n) = 2`.

Formalization notes:
* For a prime `q`, the condition `q > (p-1)^(n/(n+1))` is written `(p-1)^n < q^(n+1)`, which
  avoids real exponents.
* A safe prime is a prime `p` such that `(p-1)/2` is also prime. Every `a(n)` is an odd prime,
  so `(a(n) - 1)/2` is an exact division, and (1) says that this number is prime.
* The statement is the conjunction of (1) and (2).
-/

namespace OMA.S_oeis_a111671

/-- `p > 3` is prime and `p - 1` has a prime factor `q` with `q > (p-1)^(n/(n+1))`. -/
def Good (n p : ℕ) : Prop :=
  p.Prime ∧ 3 < p ∧ ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧ (p - 1) ^ n < q ^ (n + 1)

/-- A111671(n): the smallest such prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | Good n p}

/-- Every `a(n)` is a safe prime, and `a(n+1)/a(n)` tends to 2. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → ((a n - 1) / 2).Prime) ∧
      Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop (nhds 2) := by
  sorry

end OMA.S_oeis_a111671
