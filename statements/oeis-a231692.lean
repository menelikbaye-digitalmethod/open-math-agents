import Mathlib

/-!
# A231692: numerators of a fractional analog of Recamán's sequence

Source: https://oeis.org/A231692 (denominators: https://oeis.org/A231693)

Name of the entry: "Define a sequence of rationals by f(0)=0, thereafter f(n)=f(n-1)-1/n if that
is >= 0, otherwise f(n)=f(n-1)+1/n; a(n) = numerator of f(n)."

Conjecture (comment in the entry, N. J. A. Sloane, Nov 2013, from a posting of David Wilson to
the Sequence Fans Mailing List):
"It is conjectured that the terms of the {f(n)} sequence are distinct."

The entry continues with a comment by Don Reble (Nov 16 2013) sketching a proof by looking at the
highest power of two among the denominators of a signed sum of consecutive unit fractions.

Conventions and interpretation choices.
* Offset 0, as in the entry. `step x n` is one application of the rule to the previous value x:
  it returns x - 1/n when x - 1/n >= 0 and x + 1/n otherwise; `f 0 = 0` and
  `f (n+1) = step (f n) (n+1)`. The values are rationals (ℚ), so nothing is truncated.
* `a n` is the numerator of `f n` in lowest terms (`Rat.num`), the sequence A231692 itself. It is
  included for the data check; the conjecture is about the rationals f(n).
* "The terms of the {f(n)} sequence are distinct" is stated as injectivity of `f` on all of ℕ.

Data checks (by `#eval`): `a 0, ..., a 35` equal all 36 DATA terms of A231692, and
`f 0, ..., f 11` equal the fractions 0, 1, 1/2, 1/6, 5/12, 13/60, 1/20, 27/140, 19/280, 451/2520,
199/2520, 4709/27720 of the EXAMPLE section.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a231692

/-- One step of the rule: subtract `1/n` if the result is nonnegative, otherwise add `1/n`. -/
def step (x : ℚ) (n : ℕ) : ℚ :=
  if 0 ≤ x - 1 / (n : ℚ) then x - 1 / (n : ℚ) else x + 1 / (n : ℚ)

/-- The rationals f(n): f(0) = 0 and f(n) is obtained from f(n-1) by the rule with 1/n. -/
def f : ℕ → ℚ
  | 0 => 0
  | n + 1 => step (f n) (n + 1)

/-- A231692: a(n) is the numerator of f(n). -/
def a (n : ℕ) : ℤ := (f n).num

/-- The terms of the sequence f(n) are distinct. -/
theorem main : Function.Injective f := by
  sorry

end OMA.S_oeis_a231692
