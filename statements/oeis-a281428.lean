import Mathlib

/-!
# A281428: E.g.f. C(x) satisfies C(x) = cosh( Integral C(x)^4 dx ).

Source: https://oeis.org/A281428
Credit: @trnorga

The entry defines a(n) = (2*n)! * [x^(2*n)] C(x), where C(x) = cosh (Integral C(x)^4 dx)
with C(0) = 1. Peter Bala's conjecture of Mar 03 2026, part 1, is:

  If N is not divisible by either 2 or 3 then there exists n_0 such that
  N divides a(n) for all n >= n_0.

That is the statement below, with N ranging over all natural numbers and the
divisibility taken in the integers.

Definition used, taken verbatim from the formula section of A281428 (Seiichi
Manyama, Apr 14 2026): with A(n,k) = (2*n)! * [x^(2*n)] C(x)^k one has
A(0,k) = 1 and A(n,k) = k*(k+4)*A(n-1,k+8) - k*(k+3)*A(n-1,k+6) for n > 0, and
a(n) = A(n,1). This is an integer recurrence, so it is used directly; no power
series is formed. The same values are produced by the PARI program of the entry
which iterates S = intformal(C^5), C = 1 + intformal(S*C^4).

Only part 1 of Bala's conjecture is stated. Part 2 of the same comment
(eventual periodicity of a(n) mod N, with period dividing phi(N), when N is
divisible by 2 or by 3) is a separate claim and is not asserted here.

Numerical check (out of band): the recurrence above reproduces all 201 terms of
the entry's b-file b281428.txt (n = 0..200) exactly; a(0..11) = 1, 1, 17, 865,
88865, 15335425, 3993275825, 1462392957025, 716611617346625, 452780458211706625,
358439197464543820625, 347486061804813737430625. No a(n) with n <= 400 is
negative. For every N <= 400 with 2 not dividing N and 3 not dividing N, N
divides a(n) for every n from n_last(N) + 1 up to 400, where n_last(N) is the
largest n <= 400 with N not dividing a(n); the largest such n_last over the
whole range is 198 (at N = 397), and every prime p <= 400 has n_last(p) < p/2.
For instance 385 = 5*7*11 divides a(n) for every n >= 6, matching the example
given in the entry.
-/

namespace OMA.S_oeis_a281428

/-- A(n,k) = (2*n)! * [x^(2*n)] C(x)^k, given by the recurrence A(0,k) = 1 and
A(n,k) = k*(k+4)*A(n-1,k+8) - k*(k+3)*A(n-1,k+6) for n > 0 (A281428, formula). -/
def A : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n + 1, k => (k : ℤ) * ((k : ℤ) + 4) * A n (k + 8) - (k : ℤ) * ((k : ℤ) + 3) * A n (k + 6)

/-- A281428: a(n) = A(n,1) = (2*n)! * [x^(2*n)] C(x). -/
def a (n : ℕ) : ℤ := A n 1

/-- Peter Bala's conjecture, part 1: if N is not divisible by 2 or by 3, then N
divides a(n) for all sufficiently large n. -/
theorem main : ∀ N : ℕ, ¬ 2 ∣ N → ¬ 3 ∣ N → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → (N : ℤ) ∣ a n := by
  sorry

end OMA.S_oeis_a281428
