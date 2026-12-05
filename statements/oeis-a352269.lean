import Mathlib

/-!
# OEIS A352269, Conjecture 1: the row sums of the triangle of odd-length consecutive partitions are A341309

Source: https://oeis.org/A352269 and https://oeis.org/A341309 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-fable-5-2), submitted by @yhay81.

Entry A352269 (Omar E. Pol), offset 1: Irregular triangle read by rows: T(n,k) is the number of
parts in the partition of n into 2*k-1 consecutive parts, 1 <= k <= A351846(n). T(n,k) = 0 if no
such partition exists.
Comment of the entry: Conjecture 1: row sums give A341309.
The same claim is recorded in A341309 as: Conjecture 2: row sums of A352269.

Entry A351846: a(n) is the number of hexagonal numbers A000384 less than or equal to n, not
counting 0 as hexagonal; a(n) = floor((sqrt(8*n + 1) + 1)/4).
Entry A341309, offset 1: Sum of odd divisors of n that are <= A003056(n).
Entry A003056: n appears n+1 times; a(n) = floor((sqrt(1 + 8*n) - 1)/2).

Formalization notes:
* A partition of n into m consecutive parts is n = a + (a+1) + ... + (a+m-1) with a >= 1 (parts
  of a partition are positive). `T n k` is 2*k-1, the number of parts, when such a partition with
  m = 2*k-1 parts exists, and 0 otherwise. The first part a is at most n, so the search over
  1 <= a <= n loses nothing.
* The two floors of real square roots are written with the integer square root:
  floor((sqrt(8n+1) + 1)/4) = (Nat.sqrt (8n+1) + 1) / 4 and
  floor((sqrt(8n+1) - 1)/2) = (Nat.sqrt (8n+1) - 1) / 2, because floor((x + c)/d) depends only on
  floor(x) for integers c and d > 0. Here Nat.sqrt (8n+1) >= 1, so the subtraction is exact.
* `main` is Conjecture 1 for every n >= 1 (the offset of both entries): the sum of row n, that is
  of T(n,k) over 1 <= k <= A351846(n), equals A341309(n).
* Controls: these definitions give the rows 1; 1; 1; 1; 1; 1, 3; 1, 0; 1, 0; 1, 3; ...;
  1, 3, 5 (n = 15) of the entry's example, and A341309(1..15) = 1, 1, 1, 1, 1, 4, 1, 1, 4, 1, 1, 4,
  1, 1, 9, the entry's data.
* The entry's Conjecture 2 is about the positions of the zeros of four other sequences (A347529,
  A351819, A347263, A351824); it is a separate claim and is not part of this statement.
-/

namespace OMA.S_oeis_a352269

/-- A351846(n) = floor((sqrt(8n+1) + 1)/4): the number of positive hexagonal numbers k(2k-1) that
are at most n; the length of row n. -/
def A351846 (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) + 1) / 4

/-- A003056(n) = floor((sqrt(8n+1) - 1)/2). -/
def A003056 (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2

/-- T(n,k): the number of parts, 2k-1, of the partition of n into 2k-1 consecutive parts
a, a+1, ..., a+2k-2 (a >= 1), and 0 if there is no such partition. -/
def T (n k : ℕ) : ℕ :=
  if ∃ a ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range (2 * k - 1), (a + i) = n then 2 * k - 1 else 0

/-- A341309(n): the sum of the odd divisors of n that are at most A003056(n). -/
def A341309 (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => Odd d ∧ d ≤ A003056 n), d

/-- Conjecture 1 of A352269: the row sums of the triangle give A341309. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 (A351846 n), T n k = A341309 n := by
  sorry

end OMA.S_oeis_a352269
