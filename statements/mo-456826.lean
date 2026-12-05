import Mathlib

/-!
# A coupon collector stopping rule: stop when the repeats catch up with the new coupons

Source: https://mathoverflow.net/questions/456826
Credit: @MBMMurad

The question: coupons are drawn independently and uniformly at random from `n` types; a counter
`N` counts new coupons and a counter `O` counts coupons seen before, both starting at zero, "and
we stop the day O equals N. Question: what is the expected value of N at the end of this
process?" The asker has a heuristic that it is `Ω(n)`, with a guess for "the coefficient of n
[...] an irrational number close to 0.8". An answer's (incomplete) concentration argument puts
the stopping time near `c n` with `1 - e^{-c} = c/2`, `c ≈ 1.59`, so that `N ≈ (c/2) n`.

Formalization notes:
* After `t` draws, `N` is the number of distinct types among them and `O = t - N`; the process
  stops at the first `t ≥ 1` with `O = N`, i.e. `t = 2N`. Since `N ≤ n`, and `t - 2N` starts at
  `-1` for `t = 1` and moves by `±1`, it stops by time `2n`. So only the first `2n` draws matter,
  and the expectation is the average over all `n^(2n)` sequences `Fin (2n) → Fin n`.
* `main` states the asymptotic answer that the question and the answer point to:
  `E[N] / n → c / 2`, where `c > 0` solves `1 - exp(-c) = c/2` (the positive solution is unique,
  since `1 - exp(-c) - c/2` is strictly concave and vanishes at `0`).
* Reading check (exact computation from these definitions, by brute force for `n ≤ 4` and by the
  equivalent Markov chain): `E[N] = 1, 3/2, 55/27, 1337/512` for `n = 1, 2, 3, 4`, and
  `E[N]/n ≈ 0.7838, 0.7956, 0.7965` for `n = 100, 1000, 4000`, against `c/2 ≈ 0.79681`.
-/

namespace OMA.S_mo_456826

/-- The number of distinct coupon types among the first `t` draws of `w`. -/
def distinctCount {n : ℕ} (w : Fin (2 * n) → Fin n) (t : ℕ) : ℕ :=
  ((Finset.univ.filter (fun i : Fin (2 * n) => i.val < t)).image w).card

/-- The stopping time: the first `t ≥ 1` at which the repeats equal the new coupons. -/
noncomputable def stopTime {n : ℕ} (w : Fin (2 * n) → Fin n) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ t = 2 * distinctCount w t}

/-- The value of `N` when the process stops. -/
noncomputable def finalN {n : ℕ} (w : Fin (2 * n) → Fin n) : ℕ :=
  distinctCount w (stopTime w)

/-- The expected final value of `N` with `n` equally likely coupon types. -/
noncomputable def expectedN (n : ℕ) : ℝ :=
  (∑ w : Fin (2 * n) → Fin n, (finalN w : ℝ)) / (n : ℝ) ^ (2 * n)

/-- `E[N] / n` tends to `c / 2`, where `c > 0` solves `1 - exp(-c) = c/2`. -/
theorem main :
    ∃ c : ℝ, 0 < c ∧ 1 - Real.exp (-c) = c / 2 ∧
      Filter.Tendsto (fun n : ℕ => expectedN n / n) Filter.atTop (nhds (c / 2)) := by
  sorry

end OMA.S_mo_456826
