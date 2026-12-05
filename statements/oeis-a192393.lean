import Mathlib

/-!
# A192393 — primes just below a semiprime

Source: https://oeis.org/A192393

`A192393(n)` is the number of primes in the half-open interval
`[s - sqrt s, s)`, where `s` is the `n`-th semiprime (A001358, the numbers with exactly two
prime factors counted with multiplicity).

Conjecture (Charles R Greathouse IV, in A192393): `a(n) ~ sqrt(n log log n / (log n)^3)`,
that is, the ratio of `a(n)` to that expression tends to `1`.

Conventions taken from the entry: the `n`-th semiprime is counted from `n = 1` (`4, 6, 9, 10,
14, ...`), and the interval is closed on the left, open on the right, as confirmed by the
example `a(1) = 2` (the primes `2, 3` lie in `[4 - 2, 4)`).

Credit: @trnorga
-/

namespace OMA.S_oeis_a192393

/-- Semiprimes (A001358): products of two primes, multiplicity allowed. -/
def Semiprime (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q

/-- The `n`-th semiprime, counted from `n = 1`. -/
noncomputable def semi (n : ℕ) : ℕ := Nat.nth Semiprime (n - 1)

/-- A192393: the number of primes in `[s - sqrt s, s)`, `s` the `n`-th semiprime. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (semi n)).filter
    (fun (p : ℕ) => p.Prime ∧ (semi n : ℝ) - Real.sqrt (semi n) ≤ (p : ℝ))).card

/-- Conjecture: `a(n) ~ sqrt(n log log n / (log n)^3)`. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) /
        Real.sqrt ((n : ℝ) * Real.log (Real.log n) / (Real.log n) ^ 3))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a192393
