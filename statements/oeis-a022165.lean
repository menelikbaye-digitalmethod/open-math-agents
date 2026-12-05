import Mathlib

/-!
# A022165: First row of spectral array W(sqrt(5)-1).

Source: https://oeis.org/A022165
Credit: @VestigeClub

## The conjectures

OEIS A022165 (offset 0) is the first row `1, 5, 6, 26, 32, 136, 168, 712, ...` of the
generalized Wythoff / spectral array `W(h)` (Fraenkel and Kimberling 1994) for `h = sqrt(5) - 1`.
Its FORMULA section states:

> Conjectures: a(n) = 6*a(n-2)-4*a(n-4). G.f.: -(x+1)*(4*x^2-4*x-1) / (4*x^4-6*x^2+1).
> - _Colin Barker_, Oct 23 2014

## Definitions

* `h = Real.sqrt 5 - 1`, an irrational number in `(1, 2)`.
* `beattyA n = ⌊n * h⌋` for `n >= 1` is the lower Beatty sequence of `h`.
* `beattyB n` for `n >= 1` is the `n`-th positive integer not in `{beattyA k | k >= 1}`
  (the complementary sequence `b = setminus(1..∞, a)`), encoded via `Nat.nth` at `n - 1`.
* `a : ℕ → ℕ` (offset 0) is the first row of `W(h)` as in Fraenkel-Kimberling and the entry's
  PARI program:
  `a(0) = beattyA(1)^2`, `a(1) = beattyB(beattyA(1))`,
  `a(2k) = beattyA(a(2k - 1))` for `k >= 1`, and `a(2k + 1) = beattyB(a(2k - 1))` for `k >= 1`.
* `theorem main` states both Colin Barker's order-4 linear recurrence (for all `n >= 4`, in `ℤ`)
  and the exact rational generating function identity in `PowerSeries ℤ` with cleared denominator.
-/

namespace OMA.S_oeis_a022165

open PowerSeries

/-- The parameter `h = sqrt(5) - 1`. -/
noncomputable def h : ℝ := Real.sqrt 5 - 1

/-- Lower Beatty sequence `A(n) = ⌊n * (sqrt(5) - 1)⌋` for `n >= 1`. -/
noncomputable def beattyA (n : ℕ) : ℕ := Nat.floor ((n : ℝ) * h)

/-- Complementary sequence `B(n)` (for `n >= 1`): the `n`-th positive integer not in `range beattyA`. -/
noncomputable def beattyB (n : ℕ) : ℕ :=
  Nat.nth (fun m : ℕ => 1 ≤ m ∧ ∀ k : ℕ, 1 ≤ k → beattyA k ≠ m) (n - 1)

/-- OEIS A022165 (offset 0): first row of the spectral array `W(sqrt(5) - 1)`. -/
noncomputable def a : ℕ → ℕ
  | 0 => beattyA 1 ^ 2
  | 1 => beattyB (beattyA 1)
  | n + 2 => if n % 2 = 0 then beattyA (a (n + 1)) else beattyB (a n)

theorem main :
    (∀ n : ℕ, 4 ≤ n → (a n : ℤ) = 6 * (a (n - 2) : ℤ) - 4 * (a (n - 4) : ℤ)) ∧
    (PowerSeries.mk (fun n => (a n : ℤ)) * (4 * X ^ 4 - 6 * X ^ 2 + 1) =
      -((X + 1) * (4 * X ^ 2 - 4 * X - 1))) := by
  sorry

end OMA.S_oeis_a022165
