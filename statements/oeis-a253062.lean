import Mathlib

/-!
# A253062: Barker's recurrence and generating function

Source: https://oeis.org/A253062
Credit: @ivillar

Status: open conjecture (Colin Barker, Feb 21 2015).

A253062 (offset 1): largest order of a rooted tree that does not contain a rooted caterpillar subtree of
order n; data 0, 1, 2, 3, 5, 7, 11, 16, 23, 34, 49, 70, 103, 148, 211, 310, 445, 634, 931, 1336, ...
(reference: S. Brandt, J. Müttel and D. Rautenbach, The circumference of the square of a connected graph,
Combinatorica 34 (2014)).

Conjectures (Colin Barker, Feb 21 2015):
a(n) = a(n-1)+3*a(n-3)-3*a(n-4) for n>10.
G.f.: -x^2*(x^8-x^7+x^6-x^5+x^4+x^3-x^2-x-1) / ((x-1)*(3*x^3-1)).

Formalization: the formula section of the entry says See Maple code, and the Maple program of the entry
computes the terms as follows, which is used as the definition here: a(1..9) = 0, 1, 2, 3, 5, 7, 11, 16, 23,
and for n >= 10, a(n) = f(r-2, s), where s = n mod 3, replaced by 3 when it is 0, r = (n-s)/3, and
f(k,1) = (23*3^k-1)/2, f(k,2) = (33*3^k-1)/2, f(k,3) = (47*3^k-1)/2 (these numbers are odd before the
halving, so the division in ℕ is exact). a(0) = 0 is a convention, so that the power series with
coefficients a(n), n >= 0, is the generating function Sum_{n>=1} a(n) x^n.
`main` has two parts: the recurrence for n >= 11 (all indices are terms there), and the generating
function, stated multiplied by its denominator, as an identity of formal power series over ℤ.
-/

namespace OMA.S_oeis_a253062

/-- f(k, i) of the Maple program of the entry. -/
def f (k i : ℕ) : ℕ :=
  if i = 1 then (23 * 3 ^ k - 1) / 2 else if i = 2 then (33 * 3 ^ k - 1) / 2 else (47 * 3 ^ k - 1) / 2

/-- g(n) of the Maple program: s = n mod 3, replaced by 3 when it is 0, r = (n - s)/3, g(n) = f(r - 2, s). -/
def g (n : ℕ) : ℕ :=
  f ((n - (if n % 3 = 0 then 3 else n % 3)) / 3 - 2) (if n % 3 = 0 then 3 else n % 3)

/-- A253062 by the Maple program of the entry (a(0) = 0 is a convention). -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 5
  | 6 => 7
  | 7 => 11
  | 8 => 16
  | 9 => 23
  | n + 10 => g (n + 10)

open PowerSeries in
/-- Barker's recurrence (n >= 11) and generating function for A253062. -/
theorem main :
    (∀ n : ℕ, 11 ≤ n → (a n : ℤ) = a (n - 1) + 3 * a (n - 3) - 3 * a (n - 4)) ∧
    (PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) * (3 * X ^ 3 - 1)) =
      (-X ^ 2 * (X ^ 8 - X ^ 7 + X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2 - X - 1) : ℤ⟦X⟧)) := by
  sorry

end OMA.S_oeis_a253062
