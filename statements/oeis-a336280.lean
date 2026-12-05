import Mathlib

/-!
# OEIS A336280: primes of the form k*p + 1 dividing the Wendt determinant of p

Source: https://oeis.org/A336280 (Wendt determinant: https://oeis.org/A048954)
Credit: @lightsmite

A336280(n) is the number of consecutive primes of the form `k * prime(n) + 1`, starting with the
least such prime A035095(n), that divide the Wendt determinant `Wendt(prime(n))` = A048954(prime(n)).
The entry records two conjectures of Michael B Rees:

1. "for every prime p, the Wendt determinant Wendt(p) has all its prime factors that are greater
   than p of the form k*p + 1."
2. "for every prime p = prime(n) and its corresponding Wendt determinant W(p) there exists a finite
   number of m consecutive primes (p_1,p_2,..,p_m) of the form k*p + 1 that will divide Wendt(p)
   where p_1 is always the least prime of the form k*p + 1."

Formalization notes.
* `Wendt(n)` (A048954) is the determinant of the `n × n` circulant matrix whose first row is
  `binomial(n,0), binomial(n,1), …, binomial(n,n-1)`, each later row being the previous one shifted
  cyclically one place to the right. Mathlib's `Matrix.circulant v` has `(i, j)` entry `v (i - j)`,
  which is the transpose of that matrix, so the determinant is the same. Checked in Python: this
  gives the listed terms `1, -3, 28, -375, 3751, 0, 6835648, -1343091375, 364668913756` of A048954,
  and, counted as in the entry, the first 30 terms of A336280.
* "of the form k*p + 1" for a prime `q > p` is `q % p = 1` (then `k ≥ 1` automatically).
* Conjecture 2: since `Wendt(p) ≠ 0` for every prime `p` (it vanishes only when `6 ∣ n`), only
  finitely many primes divide it, so the "finite number" part holds trivially. Its content is that
  the run of dividing primes starts at the least prime of the form `k*p + 1`, i.e. that this least
  prime divides `Wendt(p)` (equivalently, every term of A336280 is at least 1); that is what is
  stated. Both parts were checked numerically: part 1 for all primes `p ≤ 61` and prime factors
  `q < 10^6`, part 2 for all primes `p ≤ 3000`.
-/

namespace OMA.S_oeis_a336280

/-- A048954(n): the Wendt determinant, the determinant of the `n × n` circulant matrix built from
`binomial(n, 0), …, binomial(n, n-1)`. -/
def wendt (n : ℕ) : ℤ :=
  (Matrix.circulant (fun i : Fin n => (n.choose i : ℤ))).det

/-- Rees's two conjectures recorded in A336280: (1) every prime factor `q > p` of `Wendt(p)` is of
the form `k * p + 1`; (2) the least prime of the form `k * p + 1` divides `Wendt(p)`. -/
theorem main :
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → (q : ℤ) ∣ wendt p → q % p = 1) ∧
    (∀ p q : ℕ, p.Prime → IsLeast {r : ℕ | r.Prime ∧ p < r ∧ r % p = 1} q →
      (q : ℤ) ∣ wendt p) := by
  sorry

end OMA.S_oeis_a336280
