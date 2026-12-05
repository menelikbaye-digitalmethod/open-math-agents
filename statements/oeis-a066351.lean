import Mathlib

/-!
# A066351: Bisection of A007059.

Source: https://oeis.org/A066351
Credit: @jsnider3

Formalizes the conjecture recorded in OEIS A066351 (Vaclav Kotesovec, Aug 25 2014):
`Conjecture: a(n) ~ 0.721... * 4^n / n.`

Conventions:
* The sequence has offset 0 (data 1, 2, 5, 14, 43, 140, 472, 1628, 5719, 20388, ...), equal to
  the odd-indexed bisection `A007059(2*n + 1)` of A007059 (`0, 1, 1, 2, 3, 5, 8, 14, 24, 43, ...`).
* By Joerg Arndt's characterization recorded in A007059, for `m >= 1`, `A007059(m)` is the number
  of compositions of `m` in which every part after the first is strictly smaller than the first
  part. Using Mathlib's `Composition (2 * n + 1)`, `c.blocks` is nonempty (since `2 * n + 1 > 0`),
  `c.blocks.headI` is the first part, and `c.blocks.tail` are all subsequent parts.
* The approximate leading constant `0.721...` is read as an existential real constant `c` with
  those leading decimal digits, i.e., `721 / 1000 <= c < 722 / 1000`, without inventing digits.
* Asymptotic equivalence `a(n) ~ c * 4^n / n` is stated as
  `Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (c * (4 : ℝ) ^ n / (n : ℝ))) Filter.atTop (nhds 1)`.
  At `n = 0`, division by `0` evaluates to `0` in Lean, which does not affect `Filter.atTop`.
-/

namespace OMA.S_oeis_a066351

/-- The n-th term of A066351 (offset 0), defined as `A007059(2*n + 1)`: the number of
compositions of `2 * n + 1` in which every part after the first is strictly smaller than the
first part. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Composition (2 * n + 1))).filter
    (fun c => ∀ p ∈ c.blocks.tail, p < c.blocks.headI)).card

/-- The conjecture recorded in A066351. -/
theorem main :
    ∃ c : ℝ, (721 : ℝ) / 1000 ≤ c ∧ c < (722 : ℝ) / 1000 ∧
      Filter.Tendsto
        (fun n : ℕ => (a n : ℝ) / (c * (4 : ℝ) ^ n / (n : ℝ)))
        Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a066351
