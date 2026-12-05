import Mathlib

/-!
# A242970: the growth constant of the arithmetic-formula counting function

Source: https://oeis.org/A242970
Credit: @synrize

A242970 (Jonathan Vos Post, 2014) is the decimal expansion of the constant

  `rho = lim_n f(n)^(1/n)`,

where `f(n) = A214833(n)` is the number of arithmetic formulas representing `n`: expressions
built from the constant `1` with the binary operations `+` and `*`, in which multiplication by
`1` is not allowed.  Its data line starts

  4, 0, 7, 6, 5, 6, 1, 7, 8, 5, 2, 7, 6, 0, 4, 6, 1, 9, 8, 6, ...   (= 4.076561785276046...)

The entry records the precise statement (M. F. Hasler, 2017, after Gnang, Radziwill and Sanna):
there exist constants `c > 0` and `rho > 4` such that

  `f(n) ~ c * rho^n / n^(3/2)`   as `n -> oo`,

with `rho = 4.076561785276046...` (this sequence) and `c = 0.145691854699979...` (A242955).
The asymptotic formula is the result of Gnang, Radziwill and Sanna that settles the conjecture
of Gnang and Zeilberger quoted in the entry; `rho` is the constant defined by the limit above.

Reading of the source (conventions made explicit):
* `f(n)` is the number of formula representations of `n`; the count is the one of A214833,
  whose recursion is recorded as

    `f(1) = 1`, `f(n) = sum_{i=1..n-1} f(i)*f(n-i) + sum_{d|n, 1<d<n} f(d)*f(n/d)` for `n > 1`,

  the first sum counting the formulas whose outermost operation is `+`, the second those whose
  outermost operation is `*`.  A product by the formula `1` is excluded, and that restriction
  is what makes the count finite.
* The constants `c` and `rho` are only known numerically, so the statement quantifies over them
  existentially, exactly as the entry's sentence "there exist constants c > 0 and rho > 4 such
  that ..." does.  The asymptotic is a `Filter.Tendsto` statement at infinity: the ratio of
  `f(n)` to `c * rho^n / n^(3/2)` tends to `1`.  If the asymptotic holds for some `c` and
  `rho`, then necessarily `rho = lim_n f(n)^(1/n)`, so this pins down the constant of the entry
  without printing its decimal expansion.
* `n^(3/2)` is the real power `Real.rpow`.
* A242970 has offset 1 and its terms are the decimal digits of `rho`; the digits themselves are
  not part of the formal statement, only the asymptotic formula is.

Data check: with `f` as defined below, the recursion gives

  `f(1..16) = 1, 1, 2, 6, 16, 52, 160, 536, 1796, 6216, 21752, 77504, 278720, 1013184,
  3712128, 13701204`,

which is exactly the data line of A214833.  The numerical constants agree as well:
`f(n)/f(n-1) = 4.0612716590...` for `n = 400`, `4.0689174845...` for `n = 800` and
`4.0724850119...` for `n = 1500`, tending to `rho = 4.076561785276...`; and
`f(n) * n^(3/2) / rho^n = 0.145871432746...` for `n = 400`, `0.145781475178...` for `n = 800`
and `0.145739610629...` for `n = 1500`, tending to `c = 0.145691854699...`.
-/

namespace OMA.S_oeis_a242970

/-- `f n = A214833(n)`: the number of arithmetic formulas representing `n`, that is, of
expressions built from the constant `1` with `+` and `*` in which no product has the formula
`1` as a factor.  This is the recursion recorded in A214833: the first sum counts the formulas
whose outermost operation is `+`, the second those whose outermost operation is `*`. -/
noncomputable def f (n : ℕ) : ℕ :=
  Nat.strongRecOn n fun m ih =>
    if m = 0 then 0
    else if m = 1 then 1
    else
      (((Finset.Icc 1 (m - 1)).attach).sum fun i =>
          ih i.1 (by have h := Finset.mem_Icc.mp i.2; omega) *
            ih (m - i.1) (by have h := Finset.mem_Icc.mp i.2; omega)) +
        (((Nat.divisors m).filter fun d => 1 < d ∧ d < m).attach).sum fun d =>
          ih d.1 (by have h := (Finset.mem_filter.mp d.2).2; omega) *
            ih (m / d.1) (by
              have h := (Finset.mem_filter.mp d.2).2
              exact Nat.div_lt_self (by omega) h.1)

/-- The asymptotic formula recorded in A242970: there are constants `c > 0` and `rho > 4` with
`f(n) ~ c * rho^n / n^(3/2)`.  The constants are the ones of the entry, `rho` being this
sequence (`4.076561785276...`) and `c` being A242955 (`0.145691854699979...`). -/
theorem main :
    ∃ c ρ : ℝ, 0 < c ∧ 4 < ρ ∧
      Filter.Tendsto
        (fun n : ℕ => (f n : ℝ) / (c * ρ ^ n / (n : ℝ) ^ (3 / 2 : ℝ)))
        Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a242970
