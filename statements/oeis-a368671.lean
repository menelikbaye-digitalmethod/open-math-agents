import Mathlib

/-!
# A368671: For any k >= 0, let P(k) = A368357(k) and P(-k) = A368358(k); for any n > 0, a(n) is the unique k such that P(k) = n.

Source: https://oeis.org/A368671
Credit: @timlantin

Conjecture (Mikhail Kurkov, Dec 13 2024):
  a(n) = (-1)^(L(n)+1)*(A001045(L(n)+2) - A036044(n)/2 - 1) for n > 0 where L(n) = A000523(n).

Reading of the source:
* P is the doubly-infinite permutation of the positive integers of Davis, Entringer, Graham and
  Simmons, On permutations containing no long arithmetic progressions, Acta Arith. 34 (1977),
  Fact 6, p. 87 (the definition A368357 and A368358 cite). There the blocks B_i are
    B_0 = 1,  B_{2i+1} = (2 B_{2i})' (2 B_{2i} + 1)',  B_{2i+2} = (2 B_{2i+1} + 1)' (2 B_{2i+1})',
  where B' is the block B written in reverse order, and
    P = ... B_4 B_2 B_0 B_1 B_3 ... = ..., 28, 20, 24, 16, 7, 5, 6, 4, 1, 2, 3, 8, 12, 10, 14, ...
  `B` below is this recursion verbatim.
* A368357 (offset 0) is the part of P starting at and to the right of the central 1, that is
  B_0 B_1 B_3 B_5 ...; A368358 (offset 0) is the part starting at and to the left of the 1, read
  leftwards, that is B_0 B_2' B_4' ... . `rightList t` and `leftList t` are the finite prefixes
  with t blocks after B_0. Each has more than t terms, so index k is read in the k-th prefix
  (the default value 0 of `getD` is never used; later prefixes only extend earlier ones).
* P(k) = A368357(k) and P(-k) = A368358(k) for k >= 0; the two agree at k = 0 (both are 1).
* a(n) is the unique k such that P(k) = n. The statement says exactly that the conjectured
  value is that unique k: for every n > 0 and every integer k, P(k) = n iff k is the value.
* A001045 is the Jacobsthal sequence `J` (J(0) = 0, J(1) = 1, J(n) = J(n-1) + 2 J(n-2)).
* A036044 is `BCR`: write n in binary, complement, reverse (and BCR(0) = 1 as in the entry).
  `Nat.digits 2 n` lists the binary digits from the least significant one and `Nat.ofDigits 2`
  reads a list the same way, so reversing the complemented digit list is the reversal.
  BCR(n) is even for n > 0, so the division by 2 is exact.
* A000523(n) = floor(log_2 n) = `Nat.log 2 n`.
-/

namespace OMA.S_oeis_a368671

/-- The blocks B_i of Davis et al., Fact 6. -/
def B : ℕ → List ℕ
  | 0 => [1]
  | m + 1 =>
    if Even m then
      ((B m).map (fun x => 2 * x)).reverse ++ ((B m).map (fun x => 2 * x + 1)).reverse
    else
      ((B m).map (fun x => 2 * x + 1)).reverse ++ ((B m).map (fun x => 2 * x)).reverse

/-- B_0 B_1 B_3 ... B_{2t-1}: a prefix of P read rightwards from the central 1. -/
def rightList : ℕ → List ℕ
  | 0 => B 0
  | t + 1 => rightList t ++ B (2 * t + 1)

/-- B_0 B_2' B_4' ... B_{2t}': a prefix of P read leftwards from the central 1. -/
def leftList : ℕ → List ℕ
  | 0 => B 0
  | t + 1 => leftList t ++ (B (2 * t + 2)).reverse

/-- A368357, offset 0. -/
def A368357 (k : ℕ) : ℕ := (rightList k).getD k 0

/-- A368358, offset 0. -/
def A368358 (k : ℕ) : ℕ := (leftList k).getD k 0

/-- The doubly-infinite permutation P. -/
def P (k : ℤ) : ℕ := if 0 ≤ k then A368357 k.toNat else A368358 k.natAbs

/-- A001045, the Jacobsthal numbers. -/
def J : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => J (n + 1) + 2 * J n

/-- A036044: binary complement and reverse. -/
def BCR (n : ℕ) : ℕ :=
  if n = 0 then 1 else Nat.ofDigits 2 (((Nat.digits 2 n).map (fun d => 1 - d)).reverse)

theorem main : ∀ n : ℕ, 0 < n → ∀ k : ℤ,
    P k = n ↔
      k = (-1 : ℤ) ^ (Nat.log 2 n + 1) *
        ((J (Nat.log 2 n + 2) : ℤ) - ((BCR n / 2 : ℕ) : ℤ) - 1) := by
  sorry

end OMA.S_oeis_a368671
