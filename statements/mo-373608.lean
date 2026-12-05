import Mathlib

/-!
# Geometry for an odd perfect number? (Second question)

Source: https://mathoverflow.net/questions/373608
Credit: @xor2k

The question (MathOverflow 373608) sets up, in the Hilbert space `l_2(R)` with standard basis
vectors `e_d`, with `h(n) = J_2(n)` the second Jordan totient:
  phi(n) = (1/n) sum_{d | n} sqrt(h(d)) e_d,
  phihat(n) := sum_{d | n} phi(d) = (1/n) sum_{d | n} sigma(n/d) sqrt(h(d)) e_d,
  for a prime p: zeta(p) := sum_{l = 0}^infinity (1/p^l) phi(p^l),
and states that an odd perfect number n satisfies <phihat(n), zeta(2)> = 8/3. It then says:
  It was pointed to me, that if this 'geometric approach' should work, then it has to avoid
  the even perfect numbers and the spoofs:
  I checked a few numbers, and I would be surprised if any other number $n$ satisifies the
  above equality $=8/3$.
  My question is, if it is possible to check this on a computer for more even perfect
  numbers, or give a proof, that they do not satisify the equality above, or to check for
  larger spoof numbers on a computer.

What is stated: for every natural number `n >= 1`, `<phihat(n), zeta(2)> = 8/3` holds if and
only if `n` is an odd perfect number (the post's premise together with the asker's
expectation that no other number satisfies the equality), and, as a separate conjunct, the
claim the question asks to prove: no even perfect number satisfies the equality.

Reading choices:
* Vectors of `l_2` are given by their coordinates, as functions `N -> R`; the coordinate with
  index `e` is the coefficient of `e_e`. The index `0` is not a basis index of the post; all
  vectors here have coordinate `0` there, so it does not matter.
* `J_2(n) = n^2 prod_{p prime, p | n} (1 - 1/p^2)` (the standard formula for the Jordan
  totient `J_2`), as a real number.
* The inner product of `l_2` is `<u, v> = sum_e u_e v_e`, written as a `tsum` over `N`.
* `zeta(p)` is defined by its series, taken coordinatewise (the `l_2`-limit of the series has
  these coordinates); its coordinates are then `1/(1 - 1/p^2)` at `e_1` and
  `1/(p^l sqrt(1 - 1/p^2))` at `e_{p^l}`, `l >= 1`, as in the post.
* `phihat(n)` is the finite sum over the divisors of `n` (the first form in the post).
* Perfect means `Nat.Perfect` (sum of the proper divisors equals `n`, `n > 0`).
* Not stated: the requests to check further spoof numbers on a computer (no precise claim).

Numeric check of these definitions (mpmath, 40 digits, zeta(2) truncated at 140 terms): the
inner product equals `(1/n)((4/3) sigma(n) + sum_{l=1}^{a} sigma(n/2^l))` for `n = 2^a m`,
`m` odd, for all `n <= 120`; by that formula no `n < 200000` gives `8/3`, and `n = 6, 28,
496, 8128` give `10/3, 80/21, 404/93, 1736/381`.

Disclosure: the available copy of the page (a dump ending April 2024) has no answers to this
question; later answers were not available.
-/

namespace OMA.S_mo_373608

/-- The second Jordan totient `J_2(n) = n^2 prod_{p | n} (1 - 1/p^2)`. -/
noncomputable def J2 (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ 2)

/-- Coordinates of `phi(n) = (1/n) sum_{d | n} sqrt(J_2(d)) e_d`: coordinate `e` is
`sqrt(J_2(e))/n` if `e | n`, else `0`. -/
noncomputable def phi (n : ℕ) (e : ℕ) : ℝ :=
  if e ∣ n then Real.sqrt (J2 e) / n else 0

/-- Coordinates of `phihat(n) = sum_{d | n} phi(d)`. -/
noncomputable def phiHat (n : ℕ) (e : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, phi d e

/-- Coordinates of `zeta(p) = sum_{l >= 0} (1/p^l) phi(p^l)`. -/
noncomputable def zeta (p : ℕ) (e : ℕ) : ℝ :=
  ∑' l : ℕ, (1 / (p : ℝ) ^ l) * phi (p ^ l) e

/-- The inner product of `l_2`: `<u, v> = sum_e u_e v_e`. -/
noncomputable def ip (u v : ℕ → ℝ) : ℝ :=
  ∑' e : ℕ, u e * v e

/-- `<phihat(n), zeta(2)> = 8/3` exactly for the odd perfect numbers; in particular no even
perfect number satisfies it. -/
theorem main :
    (∀ n : ℕ, 0 < n → (ip (phiHat n) (zeta 2) = 8 / 3 ↔ Odd n ∧ Nat.Perfect n)) ∧
      (∀ n : ℕ, Nat.Perfect n → Even n → ip (phiHat n) (zeta 2) ≠ 8 / 3) := by
  sorry

end OMA.S_mo_373608
