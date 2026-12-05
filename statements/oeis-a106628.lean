import Mathlib

/-!
# A106628: Anomalous prime numbers

Source: https://oeis.org/A106628
-- Credit: @julianibarz

Statement:
A106628 lists the anomalous primes. The FORMULA line of the entry states
(Charles R Greathouse IV, Aug 20 2017):
Conjecture: a(n) ~ n log n.

Conventions:
- Definition used: the equivalent characterization from the COMMENTS line (Greathouse):
  primes p such that neither q-1 nor q+1 is divisible by q-p, where q is the next prime
  larger than p. This matches the PARI and Mathematica programs of the entry and
  reproduces the listed terms 199, 211, 283, 317, 337, ...
- nextPrime p is the least prime q with p + 1 ≤ q, i.e. the next prime larger than p.
  Since q > p, the subtractions q - p and q - 1 are not truncated.
- Offset 1, as in OEIS: a n = Nat.nth IsTerm (n - 1), so a 1 = 199.
- log is the natural logarithm. a(n) ~ n log n is read as the usual asymptotic
  equivalence: a(n) / (n log n) tends to 1 as n tends to infinity. If the sequence were
  finite, Nat.nth would give 0 for large indices and the limit would fail, so the
  statement also implies that there are infinitely many anomalous primes.
-/

namespace OMA.S_oeis_a106628

/-- The next prime larger than `p`: the least prime `q` with `p + 1 ≤ q`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (p + 1))

/-- `p` is an anomalous prime: with `q` the next prime after `p`,
neither `q - 1` nor `q + 1` is divisible by `q - p`. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ ¬ (nextPrime p - p ∣ nextPrime p - 1) ∧ ¬ (nextPrime p - p ∣ nextPrime p + 1)

/-- A106628 with offset 1: `a 1 = 199`, `a 2 = 211`, ... -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a106628
