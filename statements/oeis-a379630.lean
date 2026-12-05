import Mathlib

/-!
# A379630: smallest parts of the partitions of n into consecutive parts, then the conjugate odd divisors

Source: https://oeis.org/A379630
Entry by Omar E. Pol.

Conjecture (from the entry): "Conjecture: the first A001227(n) terms in the n-th row are also
the absolute values of the n-th row of A341971."

Formalization notes.
* Offset 1; the conjecture is stated for every row n >= 1.
* A partition of n into k consecutive positive parts exists iff k >= 1, k(k+1)/2 <= n and
  k divides n - k(k-1)/2; its smallest part is (n - k(k-1)/2)/k. `parts n` lists these k in
  increasing order (every such k is at most n).
* Row n of A379630 (`row n`) is the list of smallest parts, with the partitions ordered by
  increasing number of parts, followed by the corresponding odd divisors in reverse order, where
  the divisor corresponding to k parts is k if k is odd and (smallest part + largest part) if k is
  even. This matches the triangle in the Example section (for n = 21: 21, 10, 6, 1, 7, 3, 21, 1)
  and the first 21 rows of the data.
* A001227(n) is the number of odd divisors of n.
* A003056(n) = floor((sqrt(8n+1)-1)/2) is the largest r with r(r+1)/2 <= n.
* A237048 (name): column k lists 1's interleaved with k-1 zeros and starts in row k(k+1)/2,
  rows of length A003056(n); so for 1 <= k <= A003056(n), T(n,k) = 1 iff k divides
  n - k(k+1)/2.
* A235791 (name): column k lists k copies of every positive integer in nondecreasing order,
  starting in row k(k+1)/2; so T(n,k) = (n - k(k+1)/2)/k + 1 for 1 <= k <= A003056(n).
* A341970 row n: the indices k (increasing) of the 1's in row n of A237048.
* A341971 row n: the values T(n,k) of A235791 for k in row n of A341970, negated when k is even.
* The definitions reproduce the data of A379630 (first 21 rows) and A341971 (first 9 rows).
-/

namespace OMA.S_oeis_a379630

/-- The numbers of parts k of the partitions of n into consecutive positive parts, increasing. -/
def parts (n : ℕ) : List ℕ :=
  (List.range' 1 n).filter (fun k => k * (k + 1) / 2 ≤ n ∧ k ∣ n - k * (k - 1) / 2)

/-- Smallest part of the partition of n into k consecutive parts. -/
def smallest (n k : ℕ) : ℕ := (n - k * (k - 1) / 2) / k

/-- The odd divisor corresponding to the partition of n into k consecutive parts. -/
def oddDivisorOf (n k : ℕ) : ℕ :=
  if k % 2 = 1 then k else smallest n k + (smallest n k + k - 1)

/-- Row n of A379630. -/
def row (n : ℕ) : List ℕ :=
  (parts n).map (smallest n) ++ ((parts n).map (oddDivisorOf n)).reverse

/-- A001227(n): the number of odd divisors of n. -/
def A001227 (n : ℕ) : ℕ := ((Nat.divisors n).filter (fun d => d % 2 = 1)).card

/-- A003056(n): the largest r with r(r+1)/2 <= n. -/
def A003056 (n : ℕ) : ℕ :=
  ((List.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n)).length - 1

/-- A237048(n,k) for 1 <= k <= A003056(n). -/
def A237048 (n k : ℕ) : ℕ := if (n - k * (k + 1) / 2) % k = 0 then 1 else 0

/-- A235791(n,k) for 1 <= k <= A003056(n). -/
def A235791 (n k : ℕ) : ℕ := (n - k * (k + 1) / 2) / k + 1

/-- Row n of A341970. -/
def A341970 (n : ℕ) : List ℕ :=
  (List.range' 1 (A003056 n)).filter (fun k => A237048 n k = 1)

/-- Row n of A341971. -/
def A341971 (n : ℕ) : List ℤ :=
  (A341970 n).map (fun k => (-1 : ℤ) ^ (k + 1) * (A235791 n k : ℤ))

theorem main : ∀ n : ℕ, 1 ≤ n → (row n).take (A001227 n) = (A341971 n).map Int.natAbs := by
  sorry

end OMA.S_oeis_a379630
