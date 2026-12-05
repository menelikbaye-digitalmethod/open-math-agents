/-
OEIS A329647:
Bitwise-XOR of exponents of prime factors of A108951(n), where A108951 is fully
multiplicative with a(prime(i)) = prime(i)# = Product_{j=1..i} A000040(j).
Offset: 1,4
Data: 0,1,0,2,1,3,0,3,0,2,1,2,0,3,1,4,1,1,0,3,0,2,1,5,2,3,0,2,0,0,...

Conjecture (OEIS A329647, Comments):
Positions of records are: 1, 2, 4, 6, 16, 24, 36, 54, 256, 384, 576, 864, 1296,
1944, 2916, 4374, 65536, ..., conjectured also to be the positions of the first
occurrence of each n.

Reading (as for the merged sibling oeis-a329616, the bitwise-OR version): every
value v occurs, its first occurrence is a record position, and the record positions
are exactly the positions of the first occurrences of the values.
-/
import Mathlib

namespace OMA.S_oeis_a329647

/-- Primorial `A034386(n)`: product of all primes `p <= n`. -/
def primorial (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p

/-- `A108951(n)`: completely multiplicative function sending each prime `p` to `primorial p`. -/
def a108951 (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (primorial p) ^ (n.factorization p)

/-- `A268387(m)`: bitwise XOR of the prime-factor exponents of `m` (0 for `m <= 1`). -/
def a268387 (m : ℕ) : ℕ :=
  (m.primeFactors.sort (· ≤ ·)).foldl (fun acc p => acc ^^^ m.factorization p) 0

/-- `A329647(n) = A268387(A108951(n))`. -/
def a329647 (n : ℕ) : ℕ :=
  a268387 (a108951 n)

/-- `k >= 1` is a record position of `a` (for 1-indexed sequence `a`). -/
def IsRecordPos (a : ℕ → ℕ) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j → j < k → a j < a k

/-- `k >= 1` is the position of the first occurrence of `v` in `a` (1-indexed). -/
def IsFirstOcc (a : ℕ → ℕ) (v k : ℕ) : Prop :=
  1 ≤ k ∧ a k = v ∧ ∀ j : ℕ, 1 ≤ j → j < k → a j ≠ v

theorem main :
    (∀ v : ℕ, ∃ k : ℕ, IsFirstOcc a329647 v k ∧ IsRecordPos a329647 k) ∧
    (∀ k : ℕ, IsRecordPos a329647 k ↔ ∃ v : ℕ, IsFirstOcc a329647 v k) := by
  sorry

end OMA.S_oeis_a329647
