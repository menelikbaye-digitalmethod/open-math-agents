import Mathlib

/-!
# A353735: Number of n-digit terms in A333369.

Source: https://oeis.org/A353735
Credit: @xor2k

Bernard Schott (Jul 11 2022), in the formula section of A353735:
  Conjecture 1: lim_{n->oo} a(2n+1)/a(2n-1) = 100.
  Conjecture 2: lim_{n->oo} a(2n+2)/a(2n) = 81.
Both conjectures of the entry are stated (as one conjunction); nothing is left out.

Conventions:
* A333369 (its own name): positive integers in which any odd digit, if present, occurs an odd
  number of times, and any even digit, if present, occurs an even number of times. `IsSimber m`
  says: m is positive and every digit d present in the decimal expansion of m occurs a number of
  times of the same parity as d (this is the Python test of both entries,
  all(s.count(d)%2 == int(d)%2 for d in set(s))).
* A353735 (offset 1): `a n` is the number of terms of A333369 with exactly n decimal digits, i.e.
  with `(Nat.digits 10 m).length = n`. (`a 0 = 0`; it only occurs as the denominator `a (2*n)` at
  n = 0, and in `a (2*n-1)` at n = 0 by truncated subtraction; neither affects a limit.)
* The limits are limits of real sequences indexed by n : ℕ along `Filter.atTop`; division is real
  division (a n > 0 for every n ≥ 1, so no quotient with n ≥ 1 is degenerate).

Numerical check: a Python copy of the definition gives 5, 24, 130, 792, 5080, 34584 for n = 1..6
(brute force), identical with the DATA of the entry; the closed form used in the proof,
1024*a(n) = Sum_i cN(i)*(i-10)^n - Sum_i cM(i)*(i-10)^(n-1) with cN, cM the coefficients of
(x^2+1)^5*(x^2+2x-1)^5 and (x^2-1)*(x^2+1)^4*(x^2+2x-1)^5, is identical with all 22 DATA terms.
-/

namespace OMA.S_oeis_a353735

/-- A333369: positive integers in which every digit that is present occurs a number of times
of the same parity as the digit. -/
def IsSimber (m : ℕ) : Prop :=
  0 < m ∧ ∀ d ∈ Nat.digits 10 m, (Nat.digits 10 m).count d % 2 = d % 2

/-- A353735: the number of n-digit terms of A333369. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {m : ℕ | (Nat.digits 10 m).length = n ∧ IsSimber m}

/-- Schott's Conjectures 1 and 2. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a (2 * n + 1) : ℝ) / (a (2 * n - 1) : ℝ)) Filter.atTop (nhds 100) ∧
    Filter.Tendsto (fun n : ℕ => (a (2 * n + 2) : ℝ) / (a (2 * n) : ℝ)) Filter.atTop (nhds 81) := by
  sorry

end OMA.S_oeis_a353735
