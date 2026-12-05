import Mathlib

/-!
# OEIS A266734: words on {1,1,2,2,...,n,n} avoiding the pattern 1234

Source: https://oeis.org/A266734
Credit: Sudharsan Rajendiran

A266734(n) (offset 0) is the number of words on the multiset `{1,1,2,2,3,3,...,n,n}` avoiding the
pattern 1234. R. J. Mathar conjectured (Apr 2016) a linear recurrence of order 4 with polynomial
coefficients. No range is given in the entry; we state it for all `n >= 4` (so that every index
`n - 1, ..., n - 4` is a genuine term). The identity is stated over `ℚ`, with `x` the value of `n`
in `ℚ`.

Conventions: a word is `w : Fin (2n) → Fin n` in which every letter occurs exactly twice (letters
`0..n-1` stand for `1..n`); it contains 1234 when there are positions `i < j < k < l` with
`w i < w j < w k < w l`.
-/

namespace OMA.S_oeis_a266734

/-- A266734(n): the number of words on `{1,1,...,n,n}` avoiding the pattern 1234. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (2 * n) → Fin n)).filter fun w =>
    (∀ v, (Finset.univ.filter fun i => w i = v).card = 2) ∧
      ¬ ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ w i < w j ∧ w j < w k ∧ w k < w l).card

theorem main :
    ∀ n : ℕ, 4 ≤ n → ∀ x : ℚ, x = n →
      3 * x * (620202643096396011773 - 608794959941727250938 * x + 146949290712243118000 * x^2) *
        (x + 1)^2 * (2 * x + 1)^2 * (a n : ℚ) - x * (94389117512395618060544 * x^6 -
        419724075420172456531120 * x^5 + 442263508538458916585360 * x^4 + 229131363207555256548194
        * x^3 - 477880029525553894746823 * x^2 + 160086316440678171209939 * x -
        11163647575735128211914) * (a (n - 1) : ℚ) - 3 * (x - 1) * (23820522077322908587584 * x^6
        - 1446304460086201780480376 * x^5 + 11080409117453774846145540 * x^4 -
        35494287160655892321199502 * x^3 + 57163416479212379649118767 * x^2 -
        45988763994280198223305139 * x + 14778623468656583258390502) * (a (n - 2) : ℚ) + 36 * (x -
        2) * (41902292735037258217056 * x^6 - 783254865433733876219472 * x^5 +
        5235970136340811777332552 * x^4 - 17094365117036393449118734 * x^3 +
        29518557363755878023892305 * x^2 - 25895204716899392803468055 * x +
        9075752633781608162944050) * (a (n - 3) : ℚ) - 8748 * (x - 2) * (125877543736438014048 *
        x^2 - 450267700517870762570 * x + 370949541619209268475) * (x - 3)^2 * (2 * x - 7)^2 * (a
        (n - 4) : ℚ) = 0
  := by
  sorry

end OMA.S_oeis_a266734
