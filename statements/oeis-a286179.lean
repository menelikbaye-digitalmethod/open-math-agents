import Mathlib

/-!
# A286179: Numerator of Sum_{i=1..n}(A285388(i)*A285389(i+1))/(A285388(i+1)*A285389(i)).

Source: https://oeis.org/A286179
Credit: @JeremyDevs

Formalizes the conjecture recorded in the COMMENTS section of OEIS A286179 (Ralf Steiner,
May 04 2017): Conjecture: floor(a(n)/A286178(n)) = n.
Note: the conjecture as printed appears to be FALSE: for n = 1 the sum has the single term
A285388(1)*A285389(2)/(A285388(2)*A285389(1)) = 1*32/(35*1) = 32/35, so a(1) = 32,
A286178(1) = 35 (both listed in the data) and floor(32/35) = 0, not 1. (In the listed data,
floor(a(n)/A286178(n)) = n - 1 for every n.) The theorem states the conjecture as printed, so
the expected resolution is a disproof.

Conventions:
* All sequences have offset 1, as in the OEIS. A285388 and A285389 are rendered through the
  name of A285388 and the FORMULA line of A285389: they are the numerator and the denominator
  (`Rat.num`, `Rat.den`, the reduced fraction with positive denominator) of the rational number
  x(n) = (1/n) * Sum_{k=0..n^2-1} binomial(2k,k)/4^k. This reproduces the listed data of both
  entries (1, 35, 36465, ... and 1, 32, 32768, ...).
* S(n) is the sum of the name of A286179, computed in `ℚ`; A286179(n) is its numerator `a n`
  and A286178(n) (whose name is the denominator of the same sum) is its denominator. This
  reproduces the listed data of both entries (32, 484256, ... and 35, 255255, ...).
* floor is `Int.floor` of the rational number a(n)/A286178(n); the conjecture gives no range,
  so it is read for every n ≥ 1 (the offset).
-/

namespace OMA.S_oeis_a286179

/-- x(n) = (1/n) * Sum_{k=0..n^2-1} binomial(2k,k)/4^k. -/
def x (n : ℕ) : ℚ :=
  (1 / (n : ℚ)) * ∑ k ∈ Finset.range (n ^ 2), ((2 * k).choose k : ℚ) / 4 ^ k

/-- A285388(n): the numerator of x(n). -/
def A285388 (n : ℕ) : ℤ := (x n).num

/-- A285389(n): the denominator of x(n). -/
def A285389 (n : ℕ) : ℕ := (x n).den

/-- The sum Sum_{i=1..n} (A285388(i)*A285389(i+1))/(A285388(i+1)*A285389(i)). -/
def S (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc 1 n,
    ((A285388 i : ℚ) * (A285389 (i + 1) : ℚ)) / ((A285388 (i + 1) : ℚ) * (A285389 i : ℚ))

/-- A286179(n): the numerator of S(n). -/
def a (n : ℕ) : ℤ := (S n).num

/-- A286178(n): the denominator of S(n). -/
def A286178 (n : ℕ) : ℕ := (S n).den

/-- The conjecture as printed: floor(a(n)/A286178(n)) = n for every n ≥ 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ⌊((a n : ℚ) / (A286178 n : ℚ))⌋ = (n : ℤ) := by
  sorry

end OMA.S_oeis_a286179
