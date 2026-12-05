import Mathlib

/-!
# A369022: a(n) is the least start of a run of exactly n consecutive integers with the same maximum exponent in their prime factorization, or -1 if no such run exists.

Source: https://oeis.org/A369022
Credit: @sobrien032

Definition by Amiram Eldar (2024), revision 19. The first field of `%O 1,2` gives
offset 1, and the second records that the second term is the first with absolute value greater than 1.
For each positive integer, `emax` is the largest exponent in its prime factorization.
The maximum of the empty factorization is 0, as in the entry's `emax[1] = 0`.
A run of length `n ≥ 1` starting at `s ≥ 1` covers `s` through `s + n - 1`.
The maximum exponents agree throughout, and each adjacent positive integer outside the run
has a different maximum exponent. At `s = 1` there is no left neighbor to test.
The integer-valued `a n` is the least such start, or `-1` if there is none.

Conjecture (Giorgos Kalogeropoulos, Jan 15 2024):
"a(8) <= 1770019255373287038727484868192109228824 which is the conjectured value of A219452(8)+1."

The inequality asserts an existing run and bounds its least start. The reference to
A219452(8)+1 explains the choice of the numerical cutoff, which is used literally.
-/

namespace OMA.S_oeis_a369022

/-- Maximum prime-factor exponent, with the empty maximum equal to zero. -/
def emax (m : ℕ) : ℕ := m.factorization.support.sup m.factorization

/-- A maximal constant run in the maximum-exponent function on the positive integers. -/
def IsExactRun (n s : ℕ) : Prop :=
  0 < n ∧ 0 < s ∧ (∀ i < n, emax (s + i) = emax s) ∧
    (s = 1 ∨ emax (s - 1) ≠ emax s) ∧ emax (s + n) ≠ emax s

open Classical in
/-- The least start of an exact run of length `n`, with the entry's `-1` convention. -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ s, IsExactRun n s then (Nat.find h : ℤ) else -1

theorem main : a 8 ≠ -1 ∧ a 8 ≤ 1770019255373287038727484868192109228824 := by
  sorry

end OMA.S_oeis_a369022
