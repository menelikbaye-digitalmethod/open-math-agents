import Mathlib

/-!
# A284004: a(n) = A046523(A284003(n)).

Source: https://oeis.org/A284004
Credit: @kristianstoyl

Formula line of the entry (Antti Karttunen):
  a(n) = A002110(A001222(A284003(n))) = A002110(A209281(n+1)). [Latter so far only conjectured.]

The statement is the equality marked as conjectured: for every n >= 0 (A284004 and A284003 have
offset 0, A209281 has offset 1),
  A002110(A001222(A284003(n))) = A002110(A209281(n+1)).
The first equality of the line, a(n) = A002110(A001222(A284003(n))), is not marked as a conjecture
in the entry and is not part of the statement (so A046523 is not needed).

Definitions, following the entries:
* prime(k) is the k-th prime, prime(1) = 2 (`Nat.nth Nat.Prime (k - 1)`).
* A002110(n) = prime(1)*...*prime(n) (primorial numbers), A002110(0) = 1.
* A001222(n) = bigomega(n), the number of prime factors of n counted with multiplicity.
* A006068(n) is the inverse Gray code, n XOR floor(n/2) XOR floor(n/4) XOR ..., written as the
  recursion a(0) = 0, a(n) = n XOR a(floor(n/2)).
* A019565(n) = Product_{i in I} prime(i+1), where I is the set of positions of the nonzero binary
  digits of n = Sum_{i in I} 2^i (name of A019565). `bitPrimes k n` is this product with the primes
  shifted by k, by recursion on the binary digits of n from the least significant one.
* A284003(n) = A019565(A006068(n)); the name of A284003 is
  'a(n) = A007913(A283477(n)) = A019565(A006068(n))' and the second expression is used here.
* A209281 (offset 1), name: 'Start with first run [0,1] then, for n >= 2, the n-th run has length
  2^n and is the concatenation of [a(1),a(2),...,a(2^n/2)] and [n-a(1),n-a(2),...,n-a(2^n/2)].'
  `run n` is the n-th run (`run 1 = [0,1]`; `run 0 = [0]` is only a convention and is never read),
  and a(n) is the n-th term of the n-th run. Subtraction is on natural numbers; it never truncates
  because the terms of the (n-1)-th run are at most n-1.

Data checks. `A209281 1, ..., A209281 14` and the first 50 terms of `run 7` were evaluated and agree
with the DATA of A209281 (0, 1, 2, 1, 3, 2, 1, 2, 4, 3, 2, 3, 1, 2, 3, 2, 5, 4, ...); `A006068 0..19`
agree with A006068 (0, 1, 3, 2, 7, 6, 4, 5, 15, 14, 12, 13, 8, 9, 11, 10, 31, 30, 28, 29). The n-th
prime is not computable in Lean, so A284003 was evaluated with the same recursion and the table
2, 3, 5, 7, 11, 13, 17 in place of `prime`: the 32 values 1, 2, 6, 3, 30, 15, 5, 10, 210, 105, 35,
70, 7, 14, 42, 21, 2310, ... agree with the DATA of A284003, and the primorials of their numbers of
prime factors 1, 2, 6, 2, 30, 6, 2, 6, 210, 30, 6, 30, 2, 6, 30, 6, 2310, 210, 30, 210, 6, 30, 210,
30, 2 are the first 25 terms of A284004.
-/

namespace OMA.S_oeis_a284004

/-- prime(k), the k-th prime (A000040, offset 1): prime(1) = 2, prime(2) = 3, ... -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- A002110: the primorial numbers, A002110(n) = prime(1) * ... * prime(n), A002110(0) = 1. -/
noncomputable def A002110 (n : ℕ) : ℕ := ∏ k ∈ Finset.Icc 1 n, prime k

/-- A001222: bigomega, the number of prime factors of n counted with multiplicity. -/
def A001222 (n : ℕ) : ℕ := n.primeFactorsList.length

/-- A006068: the inverse Gray code, a(n) = n XOR floor(n/2) XOR floor(n/4) XOR ...,
written as the recursion a(0) = 0, a(n) = n XOR a(floor(n/2)). -/
def A006068 : ℕ → ℕ
  | 0 => 0
  | (n + 1) => (n + 1) ^^^ A006068 ((n + 1) / 2)
decreasing_by omega

/-- The product of prime(k + i + 1) over the positions i >= 0 of the 1-bits of n
(position 0 is the least significant bit). -/
noncomputable def bitPrimes (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | (n + 1) => (if (n + 1) % 2 = 1 then prime (k + 1) else 1) * bitPrimes (k + 1) ((n + 1) / 2)
decreasing_by omega

/-- A019565: a(n) = Product_{i in I} prime(i+1), where I is the set of positions of the 1-bits
of n = Sum_{i in I} 2^i. -/
noncomputable def A019565 (n : ℕ) : ℕ := bitPrimes 0 n

/-- A284003(n) = A019565(A006068(n)), offset 0. -/
noncomputable def A284003 (n : ℕ) : ℕ := A019565 (A006068 n)

/-- The runs of A209281: the first run is [0, 1]; for n >= 2 the n-th run is the (n-1)-th run
followed by the list of n - x for x in the (n-1)-th run. (`run 0 = [0]` is only a convention.) -/
def run : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | (n + 2) => run (n + 1) ++ (run (n + 1)).map (fun x => (n + 2) - x)

/-- A209281 (offset 1): a(n) is the n-th term of the n-th run (the n-th run has 2^n >= n terms and
every run is an initial segment of the next one). -/
def A209281 (n : ℕ) : ℕ := (run n).getD (n - 1) 0

theorem main : ∀ n : ℕ, A002110 (A001222 (A284003 n)) = A002110 (A209281 (n + 1)) := by
  sorry

end OMA.S_oeis_a284004
