import Mathlib

/-!
# A073089: a(n) = (1/2)*(4n - 3 - Sum_{k=1..n} A007400(k)).

Source: https://oeis.org/A073089
Credit: @xor2k

Velin Yanev (Feb 01 2021), in the formula section of A073089:
  Conjecture: a(n) = (1 + (-1)^A057661(n - 1))/2 for all n > 1.
(The same formula line starts with the separate formula a(n) = A014577(n-2) + A056594(n), which is
not marked as a conjecture and is not stated here. The entry meanwhile also carries a proof comment
for the conjecture by Lien-Hung Su, Nov 06 2026.)

Conventions:
* a(n), offset 1, is defined as the NAME of A073089 defines it:
  a(n) = (1/2)*(4n - 3 - Sum_{k=1..n} A007400(k)), as an integer; `/ 2` is integer division. Remark: the
  division is exact for every n ≥ 1 (2 * a(n) = 4n - 3 - Sum); this is not part of `main`, it is
  proved as a lemma inside the proof file.
* REVIEW FLAG: A007400 (offset 0) is by its NAME the continued fraction for Sum_{n>=0} 1/2^(2^n).
  Here it is NOT defined as that continued fraction but by the recurrence given in the formula
  section of A007400 by Ralf Stephan (May 17 2005), which the entry states without a conjecture
  mark and which the Maple, Mathematica, PARI and Scheme programs of the entry use:
    a(0)=0, a(1)=1, a(2)=4; for n > 2:
    a(8k) = a(8k+3) = 2; a(8k+4) = a(8k+7) = a(16k+5) = a(16k+14) = 4; a(16k+6) = a(16k+13) = 6;
    a(8k+1) = a(4k+1); a(8k+2) = a(4k+2).
  That this recurrence gives the continued fraction is not proved here.
* A057661(n) = Sum_{k=1..n} lcm(n,k)/n, its own definition (offset 1; the divisions are exact).
  The conjecture uses it at n - 1 ≥ 1.
* The right-hand side (1 + (-1)^A057661(n-1))/2 is computed in ℤ; its numerator is 0 or 2.

Numerical check: a Python copy of the definitions gives
  a(1..25) = 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0
  (compared with DATA of A073089: identical for all 105 terms),
  A007400(0..24) = 0, 1, 4, 2, 4, 4, 6, 4, 2, 4, 6, 2, 4, 6, 4, 4, 2, 4, 6, 2, 4, 4, 6, 4, 2
  (compared with DATA of A007400: identical for all 99 terms),
  A057661(1..20) = 1, 2, 4, 6, 11, 11, 22, 22, 31, 32, 56, 39, 79, 65, 74, 86, 137, 92, 172, 116
  (compared with DATA of A057661: identical for all 55 terms),
and the conjecture holds for 2 ≤ n < 2000.
-/

namespace OMA.S_oeis_a073089

/-- A007400 (offset 0) by Ralf Stephan's recurrence from the formula section of A007400. -/
def A007400 (n : ℕ) : ℕ :=
  if h : n < 3 then (if n = 0 then 0 else if n = 1 then 1 else 4)
  else if n % 8 = 0 ∨ n % 8 = 3 then 2
  else if n % 8 = 4 ∨ n % 8 = 7 ∨ n % 16 = 5 ∨ n % 16 = 14 then 4
  else if n % 16 = 6 ∨ n % 16 = 13 then 6
  else if n % 8 = 1 then A007400 ((n + 1) / 2)
  else A007400 ((n + 2) / 2)
termination_by n
decreasing_by all_goals omega

/-- A057661 (offset 1): Sum_{k=1..n} lcm(n,k)/n. -/
def A057661 (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, Nat.lcm n k / n

/-- A073089 (offset 1): a(n) = (1/2)*(4n - 3 - Sum_{k=1..n} A007400(k)). -/
def a (n : ℕ) : ℤ := (4 * (n : ℤ) - 3 - ∑ k ∈ Finset.Icc 1 n, (A007400 k : ℤ)) / 2

/-- Yanev's conjecture: a(n) = (1 + (-1)^A057661(n - 1))/2 for all n > 1. -/
theorem main : ∀ n : ℕ, 1 < n → a n = (1 + (-1) ^ A057661 (n - 1)) / 2 := by
  sorry

end OMA.S_oeis_a073089
