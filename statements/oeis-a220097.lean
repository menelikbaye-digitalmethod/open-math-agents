import Mathlib

/-!
# OEIS A220097: words on {1,1,2,2,...,n,n} avoiding the pattern 123

Source: https://oeis.org/A220097
Credit: Sudharsan Rajendiran

A220097(n) (offset 0) is the number of words using each of the letters `1, ..., n` exactly twice
that avoid the pattern `123`, i.e. have no strictly increasing subsequence of length 3.
Benedict W. J. Irwin conjectured (Oct 2016) that
`a(n) = (2/Pi) Integral_{t=0..1} sqrt((1-t)/t) (16t^2 - 4t)^n dt
      = Catalan(2n) 2F1(-1-2n, -n; 1/2-2n; 1/4)`.
We state both equalities as a conjunction.

Conventions: a word is `w : Fin (2n) → Fin n` in which every letter occurs exactly twice; it
avoids `123` when there are no positions `i < j < k` with `w i < w j < w k`. The hypergeometric
series terminates because the Pochhammer symbol `(-n)_k` vanishes for `k > n` (and
`(1/2-2n)_k` never vanishes), so `2F1(-1-2n, -n; 1/2-2n; 1/4)` is the finite sum
`Sum_{k=0..n} (-1-2n)_k (-n)_k / ((1/2-2n)_k k!) (1/4)^k` over `ℚ`, with the rising factorial
`(x)_k = (ascPochhammer ℚ k).eval x`. The integral is the interval integral over `[0, 1]`
of the real function `sqrt((1-t)/t) (16t^2 - 4t)^n` (integrable: the singularity at `0` is
`t^(-1/2)`).
-/

namespace OMA.S_oeis_a220097

/-- A220097(n): the number of `123`-avoiding words in which each of `n` letters occurs twice. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (2 * n) → Fin n)).filter fun w =>
    (∀ c : Fin n, (Finset.univ.filter fun i => w i = c).card = 2) ∧
      ∀ i j k : Fin (2 * n), i < j → j < k → ¬ (w i < w j ∧ w j < w k)).card

/-- The rising factorial `(x)_k` over `ℚ`. -/
noncomputable def poch (x : ℚ) (k : ℕ) : ℚ := (ascPochhammer ℚ k).eval x

/-- The terminating hypergeometric value `2F1(-1-2n, -n; 1/2-2n; 1/4)`. -/
noncomputable def hyp (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    poch (-1 - 2 * n) k * poch (-(n : ℚ)) k / (poch (1 / 2 - 2 * n) k * k.factorial) * (1 / 4) ^ k

theorem main :
    ∀ n : ℕ,
      (a n : ℝ) = 2 / Real.pi *
          ∫ t in (0 : ℝ)..1, Real.sqrt ((1 - t) / t) * (16 * t ^ 2 - 4 * t) ^ n ∧
        (a n : ℚ) = (catalan (2 * n) : ℚ) * hyp n := by
  sorry

end OMA.S_oeis_a220097
