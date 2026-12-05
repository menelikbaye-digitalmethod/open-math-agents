import Mathlib

/-!
# A084391: For n>3, a(n) = smallest number divisible by exactly n-2 previous terms; a(n)=n for n<=3.

Source: https://oeis.org/A084391
Credit: @timlantin

Conjecture (Ralf Stephan, Feb 03 2004), as printed in the entry:
  G.f. [x * (6x^6-6x^5-4x^3-3x^2-2x-1)]/(1-6x^4) (conjectured).

Reading of the source:
* Offset 1. Name: For n>3, a(n) = smallest number divisible by exactly n-2 previous terms;
  a(n)=n for n<=3. Data: 1, 2, 3, 4, 6, 18, 12, 24, 36, 108, 72, 144, 216, 648, ...
* Distinctness. The new term has to be different from all previous terms. The name does not say
  so, but the data forces it: read literally, a(4) would be 2 (divisible by exactly two of
  1, 2, 3), whereas the entry lists a(4) = 4. The entry has no Maple, Mathematica or PARI program
  to consult. With the clause `not among the previous terms`, an exact search reproduces all 38
  listed terms (and 44 terms agree with the conjectured g.f.). So `a n` below is the least
  positive integer that is not a previous term and that is divisible by exactly `n - 2` of the
  `n - 1` previous terms. (Another repair, used by the jOEIS implementation, counts the previous
  terms that divide m and are different from m. That reading was not checked separately here.)
* Sign. As printed, the g.f. has the wrong overall sign: its expansion starts -x - 2x^2 - 3x^3,
  while the terms are positive. The intended series is the negative of the printed one,
    A(x) = -x (6x^6 - 6x^5 - 4x^3 - 3x^2 - 2x - 1) / (1 - 6x^4)
         = (x + 2x^2 + 3x^3 + 4x^4 + 6x^6 - 6x^7) / (1 - 6x^4),
  which expands to x + 2x^2 + 3x^3 + 4x^4 + 6x^5 + 18x^6 + 12x^7 + 24x^8 + ..., the data. The
  entry states no recurrence or closed form, so the g.f. is stated, with this sign.
* The g.f. is stated with the denominator cleared, as an identity of formal power series over ℤ:
  A(x) (1 - 6x^4) = -x (6x^6 - 6x^5 - 4x^3 - 3x^2 - 2x - 1), where A(x) = sum_{n>=1} a(n) x^n.
  Comparing coefficients, this says a(1..7) = 1, 2, 3, 4, 6, 18, 12 and a(n+4) = 6 a(n) for n >= 4.
-/

namespace OMA.S_oeis_a084391

/-- A084391, offset 1 (`a 0 = 0` is a dummy value, so that the generating function has no
constant term). For `n ≤ 3`, `a n = n`. For `n > 3`, `a n` is the least positive integer `m` that
is not among `a 1, ..., a (n-1)` and such that exactly `n - 2` of the indices `i` in
`1, ..., n-1` satisfy `a i ∣ m`. (`sInf` of the empty set of naturals is `0`; the candidate set
is in fact never empty.) -/
noncomputable def a : ℕ → ℕ
  | n =>
    if n ≤ 3 then n
    else sInf {m : ℕ | 0 < m ∧ (∀ i : Fin n, 1 ≤ i.1 → a i.1 ≠ m) ∧
      (Finset.univ.filter (fun i : Fin n => 1 ≤ i.1 ∧ a i.1 ∣ m)).card = n - 2}
  decreasing_by all_goals exact Fin.is_lt _

theorem main :
    (PowerSeries.mk fun n => (a n : ℤ)) * (1 - 6 * PowerSeries.X ^ 4) =
      -(PowerSeries.X * (6 * PowerSeries.X ^ 6 - 6 * PowerSeries.X ^ 5 - 4 * PowerSeries.X ^ 3
        - 3 * PowerSeries.X ^ 2 - 2 * PowerSeries.X - 1)) := by
  sorry

end OMA.S_oeis_a084391
