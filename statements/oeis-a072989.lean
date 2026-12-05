import Mathlib

/-!
# A072989: Numbers m>0 such that the number of solutions to x^m==1 (mod m), 1<=x<=m, is not equal to gcd(m, phi(m)).

Source: https://oeis.org/A072989
Credit: @kristianstoyl

The conjecture listed in the entry (comment by the author of the sequence):
* Conjecture: limit of a(n)/n is zero.

(A later comment in the entry, by M. F. Hasler, says that this conjecture is certainly wrong as
stated, because an increasing sequence of positive integers has a(n) >= n. The statement below is
the conjecture as written; it is expected to be settled by a disproof.)

Conventions:
- `sols m` is the number of x with 1 <= x <= m and x^m == 1 (mod m), and phi is Euler's totient.
- `InSeq m` says that m is a term: m > 0 and `sols m` is different from gcd(m, phi(m)).
- Offset 1: a(n) is the n-th term in increasing order, `a n = Nat.nth InSeq (n - 1)`
  (`Nat.nth` counts from 0). If only finitely many numbers satisfied `InSeq`, `Nat.nth` would
  return 0 beyond the last term.
- The limit of a(n)/n is the limit of the real sequence `a n / n` as n tends to infinity.

Data check: evaluated in Lean, the numbers m <= 240 with `InSeq m` are exactly the 54 terms listed
in the OEIS entry (20, 30, 40, 42, ..., 238, 240).
-/

namespace OMA.S_oeis_a072989

/-- The number of solutions of x^m == 1 (mod m) with 1 <= x <= m. -/
def sols (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter fun x => x ^ m ≡ 1 [MOD m]).card

/-- `m` is a term of A072989. -/
def InSeq (m : ℕ) : Prop :=
  0 < m ∧ sols m ≠ Nat.gcd m (Nat.totient m)

/-- A072989(n), offset 1: the n-th positive integer m with `InSeq m`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth InSeq (n - 1)

theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a072989
