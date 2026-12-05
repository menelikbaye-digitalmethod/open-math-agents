import Mathlib

/-!
# OEIS A331121: a(n) is the smallest positive integer k for which tau(k) does not divide sigma(n).

Source: https://oeis.org/A331121
Credit: @YevhenDiachenko0

The entry's comment: 'Conjecture: consecutive u satisfying the equation a(u) = 4 are consecutive
elements of a sequence defined as follows: (A024614 \ A088535) \ A074384. The conjecture was
checked for 10^6 consecutive integers.'  We state it as the equality of the two sets of positive
integers.  Definitions, quoted from the OEIS entries:
* A331121: 'a(n) is the smallest positive integer k for which tau(k) does not divide sigma(n)'
  (offset 1), with tau = number of divisors and sigma = sum of divisors.  The least element is
  taken with `sInf` (the set is never empty, so no junk value occurs).
* A024614: 'Numbers of the form x^2 + xy + y^2, where x and y are positive integers.'
* A088535: 'n representable as x^2+xy+y^2 and such that 3 divides sigma(n)', formula
  'n in A003136 and in A087943' (A003136: Loeschian numbers, x and y integers; A087943: 'Numbers n
  such that 3 divides sigma(n)'); a sequence of positive integers (first term 49).
* A074384: 'Solutions to sigma(x) == 5 (mod 6).' (positive integers x).
-/

namespace OMA.S_oeis_a331121

/-- Sum of the divisors of `n`. -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ Nat.divisors n, d

/-- Number of divisors of `n`. -/
def tau (n : ℕ) : ℕ := (Nat.divisors n).card

/-- A331121: the smallest positive integer `k` for which `tau k` does not divide `sigma n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ ¬ tau k ∣ sigma n}

/-- A024614: numbers of the form `x^2 + x*y + y^2` with `x`, `y` positive integers. -/
def A024614 : Set ℕ := {n | ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + x * y + y ^ 2}

/-- A088535: positive `n` representable as `x^2 + x*y + y^2` (integers `x`, `y`) with `3 ∣ sigma n`. -/
def A088535 : Set ℕ :=
  {n | 0 < n ∧ (∃ x y : ℤ, (n : ℤ) = x ^ 2 + x * y + y ^ 2) ∧ 3 ∣ sigma n}

/-- A074384: positive `n` with `sigma n ≡ 5 (mod 6)`. -/
def A074384 : Set ℕ := {n | 0 < n ∧ sigma n % 6 = 5}

theorem main : {u : ℕ | 0 < u ∧ a u = 4} = (A024614 \ A088535) \ A074384 := by
  sorry

end OMA.S_oeis_a331121
