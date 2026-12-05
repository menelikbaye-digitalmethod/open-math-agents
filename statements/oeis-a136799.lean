import Mathlib

/-!
# A136799: last term in a run of at least 3 consecutive composite integers

Source: https://oeis.org/A136799
Credit: @synrize

A136799 (Jonathan Vos Post, 2008) lists, in increasing order, the last terms `m` of the maximal
runs of at least 3 consecutive composite integers.  Its data line starts

  10, 16, 22, 28, 36, 40, 46, 52, 58, 66, 70, 78, 82, 88, 96, 100, 106, 112, 126, 130, ...

The entry records the asymptotic formula (Charles R. Greathouse IV, 2015)

  a(n) ~ n * log n,

where `log` is the natural logarithm.  This is the claim formalised here: the `n`-th term is
asymptotic to `n * log n`.

Reading of the source (conventions made explicit):
* The entry's comment gives the equivalent description of the terms used in the definition below:
  the composite `m` such that `m - 1` is composite and `m + 1` is not, i.e. `m + 1` is prime.
  (The comment says this is the same as being the last term of a run of at least 2 consecutive
  composite integers, and the entry's title uses at least 3; runs of exactly 2 consecutive
  composite integers do not exist, so all three descriptions select the same numbers.)
* The offset of the entry is 1.  The sequence `a` below is indexed from 0, so `a 0 = 10` is the
  first term A136799(1); shifting the index by one does not change the asymptotic relation, since
  `(n + 1) * log (n + 1) / (n * log n)` tends to `1`.
* `a n` is the least `m` such that exactly `n + 1` terms are `<= m`; it is written with
  `Nat.nth` for the set of terms.

Data check: with the definition below the terms begin
`10, 16, 22, 28, 36, 40, 46, 52, 58, 66, 70, 78, 82, 88, 96, 100, 106, 112, 126, 130, 136, ...`,
matching the data line of the entry (which lists the first 21 terms).  There are 1022 terms `<= 10^4`
and 8366 terms below `10^5`, and the ratio `a(n) / (n * log n)` equals `1.4138...` for `n = 1000`
and `1.3233...` for `n = 8366`, decreasing towards `1` as predicted by the asymptotic formula.
-/

namespace OMA.S_oeis_a136799

/-- `m` is a term of A136799: `m` is composite, `m - 1` is composite and `m + 1` is prime. -/
def IsTerm (m : ℕ) : Prop :=
  1 < m ∧ ¬ m.Prime ∧ 1 < m - 1 ∧ ¬ (m - 1).Prime ∧ (m + 1).Prime

/-- A136799, indexed from 0: the `(n+1)`-st term of the sequence. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth IsTerm n

/-- The asymptotic formula recorded in A136799: the `n`-th term of the sequence is asymptotic to
`n * log n`. -/
theorem main :
    Filter.Tendsto
      (fun n : ℕ => (a n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a136799
