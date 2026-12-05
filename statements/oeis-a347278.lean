import Mathlib

/-!
# A347278: upward crossings of the twin prime count over the Hardy–Littlewood prediction

Source: https://oeis.org/A347278
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Sequence (Hugo Pfoertner, OEIS A347278, 2021). Let `p(k)` be the lesser member of the `k`-th twin
prime pair (`p(1) = 3`, `p(2) = 5`, `p(3) = 11`, ..., OEIS A001359) and put
`d(k) = k / ∫_2^{p(k)} dx / log(x)^2 - C`, where `C = 2 ∏_{p > 2 prime} (1 - 1/(p-1)^2)`
`= 1.3203236...` (OEIS A114907) is the constant of the first Hardy–Littlewood conjecture for twin
primes. A347278 lists `p(m)` for the indices `m` with `d(m) > 0` and `d(m-1) < 0`: the places where
the number of twin prime pairs seen so far rises above the Hardy–Littlewood prediction after having
been below it (A347279 lists the crossings in the other direction). The first term `1369391` is the
Skewes number for twin primes, and the b-file lists 12135 terms.

Formalized here: whether A347278 is infinite, that is, whether the twin prime count crosses the
Hardy–Littlewood prediction from below infinitely often. Wolf (arXiv:1107.2809) conjectures that the
number of sign changes of `π₂(x) - C Li₂(x)` up to `T` grows like `√T / log T`. No proof of
infinitely many sign changes is known; the statement implies that there are infinitely many twin
primes.
`main` states that the set of indices `k` with `d(k+1) < 0 < d(k+2)` is infinite. A disproof is an
index beyond which no upward crossing happens.

Conventions:
* `lesserTwin k` is the `k`-th prime `p` with `p + 2` prime, counted from `k = 0`, so
  `lesserTwin k = p(k+1)` and `dev k = d(k+1)`. The term of A347278 for `k` in the set of `main` is
  `lesserTwin (k + 1)`.
* `li2 x` is the interval integral of `1 / log(t)^2` from `2` to `x`, as in the PARI program of
  the entry.
* If there were only finitely many twin primes, `Nat.nth` gives `0` past the last one, where
  `li2 0 = 0` (the integrand is not integrable across `t = 1`), so `dev = -C < 0` there and the set
  of `main` is finite.
-/

namespace OMA.S_oeis_a347278

/-- The `k`-th lesser twin prime, counted from `k = 0`: `3, 5, 11, 17, 29, ...` (OEIS A001359). -/
noncomputable def lesserTwin (k : ℕ) : ℕ :=
  Nat.nth (fun p => p.Prime ∧ (p + 2).Prime) k

/-- The integral of `1 / log(t)^2` from `2` to `x`. -/
noncomputable def li2 (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2

/-- The Hardy–Littlewood twin prime constant `C = 2 ∏_{p > 2} (1 - 1/(p-1)^2) = 1.3203...`
(OEIS A114907). -/
noncomputable def hlConstant : ℝ :=
  2 * ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p.val : ℝ) - 1) ^ 2)

/-- `dev k = d(k+1) = (k+1) / li2 (p(k+1)) - C`, the relative excess of the number `k + 1` of twin
prime pairs up to the `(k+1)`-th one over the Hardy–Littlewood prediction. -/
noncomputable def dev (k : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) / li2 (lesserTwin k) - hlConstant

/-- A347278 is infinite: the twin prime count rises above the Hardy–Littlewood prediction
infinitely often. -/
theorem main : Set.Infinite {k : ℕ | dev k < 0 ∧ 0 < dev (k + 1)} := by
  sorry

end OMA.S_oeis_a347278
