import Mathlib

/-!
# A089588: Hanna's conjecture a(2^k+1) = 2, which fails at k = 1

Source: https://oeis.org/A089588
Credit: @ivillar

Status: false as stated (counterexample k = 1: a(3) = A089587(9) = 7), kept as the target of a
disproof.

A089587 (offset 1): a(n) is the smallest integer k, 0 < k < n, that most often satisfies the
condition k^m > k^(m+1) (modulo n) as m varies from 1 to n-1, for n > 2, with a(1) = 0 and
a(2) = 1.

A089588 (offset 0): a(n) = A089587(2^n+1) for n >= 0; data 1, 2, 2, 7, 2, 9, 38, 79, 2, 220, ...

Conjecture (formula section of A089588, Paul D. Hanna, Nov 2003): a(2^k+1) = 2 for k >= 0.

Formalization: `descCount n k` is the number of m in 1..n-1 with (k^(m+1) mod n) < (k^m mod n);
`A089587 n` is 0 for n = 1, 1 for n = 2, and otherwise the least k with 0 < k < n whose count is
maximal among all j with 0 < j < n (the same reading as the statement of A089587 on main).
`a n = A089587(2^n + 1)`, and `main` is the conjecture exactly as printed, a(2^k + 1) = 2 for
every k >= 0. It fails at k = 1, since a(3) = A089587(9) = 7 (the data list a(3) = 7). The
probable intended reading a(2^k) = 2 fails as well, at k = 5 (A089587(2^32+1) is not 2; see the
disproof of the statement of A089587 on main).
-/

namespace OMA.S_oeis_a089588

/-- Number of m in {1, ..., n - 1} such that (k^(m+1) mod n) < (k^m mod n). -/
def descCount (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 (n - 1)).filter (fun m => k ^ (m + 1) % n < k ^ m % n)).card

/-- A089587(n): 0 for n = 1, 1 for n = 2, and for n > 2 the smallest k with 0 < k < n
maximizing `descCount n k`. -/
noncomputable def A089587 (n : ℕ) : ℕ :=
  if n = 1 then 0 else if n = 2 then 1 else
    sInf {k : ℕ | 0 < k ∧ k < n ∧ ∀ j : ℕ, 0 < j → j < n → descCount n j ≤ descCount n k}

/-- A089588(n) = A089587(2^n + 1). -/
noncomputable def a (n : ℕ) : ℕ := A089587 (2 ^ n + 1)

/-- The conjecture as printed: a(2^k + 1) = 2 for k >= 0. -/
theorem main : ∀ k : ℕ, a (2 ^ k + 1) = 2 := by
  sorry

end OMA.S_oeis_a089588
