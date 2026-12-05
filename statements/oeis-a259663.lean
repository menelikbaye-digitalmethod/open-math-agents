import Mathlib

/-!
# A259663: rows n = 2 and n = 3 of the dropping-time array of reduced Collatz sequences

Source: https://oeis.org/A259663 (OEIS A259663, Bob Selcoe, square array T(n,k) of "Dropping
Times" in reduced Collatz sequences; formula of Bob Selcoe, Jul 15 2017)

> Coefficients are least residues in congruence classes T(n,k) mod 2^(n+k). Let T"(n,k) be all
> members of that class.
> Let reduced Collatz sequences (R) be Collatz sequences (C) showing only odd terms; and let S be
> the initial term in R and C, denoted as R(S) and C(S), respectively.
> Define "Dropping Time" (D(S)) as the first term in R(S) < its preimage (P(S)).
> When S is in T"(n,k): k is the number of terms in R(S) from S to D(S), and n is the number of
> halving steps in C(S) from P(S) to D(S).
> The array is constructed by the following:
> T(2,k) = 2^k-1 when k is odd, T(2,k) = 3*2^k-1 when k is even
> T(3,k) = 7*2^k-1 when k is odd; T(3,k) = 5*2^k-1 when k is even

What is stated: Selcoe's closed forms for the rows n = 2 and n = 3, which the entry records without
proof. For every k ≥ 1 and every odd S > 1: S is in the class T"(2,k) (its dropping time is reached
after k terms, with 2 halving steps from P(S) to D(S)) if and only if S ≡ T(2,k) (mod 2^(2+k)), with
T(2,k) given by the formula above; and likewise for n = 3 with modulus 2^(3+k). Since each formula
value is < 2^(n+k), it is the least residue of the class, which is how the entry defines T(n,k).
This is a special case: the rule given in the entry for the rows n ≥ 4 is not stated here.

Conventions:
* The reduced Collatz map sends an odd x to the odd part of 3x + 1, i.e.
  `(3x + 1) / 2 ^ padicValNat 2 (3x + 1)`; `R S i` is the i-th term of R(S), with `R S 0 = S`.
* D(S) = R S k where k ≥ 1 is the first index with `R S k < R S (k - 1)` (all earlier terms are
  ≥ their preimages); then k counts the terms of R(S) after S up to D(S), P(S) = R S (k - 1), and the
  number of halving steps in C(S) from P(S) to D(S) is the 2-adic valuation of 3 P(S) + 1.
* S = 1 is excluded: R(1) is constant, so 1 has no dropping time, although 1 ≡ T(2,1) = 1 (mod 8).
  Every odd S > 1 has a dropping time.
-/

namespace OMA.S_oeis_a259663

/-- The reduced Collatz map: the odd part of `3x + 1`. -/
def red (x : ℕ) : ℕ := (3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1)

/-- `R S i`: the `i`-th term of the reduced Collatz sequence R(S), with `R S 0 = S`. -/
def R (S i : ℕ) : ℕ := red^[i] S

/-- `S` is in the class T"(n,k): the first term of R(S) smaller than its preimage is the `k`-th term
after `S`, and `n` halving steps lead from that preimage to it in C(S). -/
def InClass (n k S : ℕ) : Prop :=
  1 ≤ k ∧ (∀ i : ℕ, 1 ≤ i → i < k → R S (i - 1) ≤ R S i) ∧ R S k < R S (k - 1) ∧
    padicValNat 2 (3 * R S (k - 1) + 1) = n

/-- Selcoe's formula for the row n = 2. -/
def T2 (k : ℕ) : ℕ := if k % 2 = 1 then 2 ^ k - 1 else 3 * 2 ^ k - 1

/-- Selcoe's formula for the row n = 3. -/
def T3 (k : ℕ) : ℕ := if k % 2 = 1 then 7 * 2 ^ k - 1 else 5 * 2 ^ k - 1

/-- Rows n = 2 and n = 3 of A259663: the classes T"(2,k) and T"(3,k) are the residue classes of
T(2,k) mod 2^(2+k) and of T(3,k) mod 2^(3+k). -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∀ S : ℕ, Odd S → 1 < S →
    (InClass 2 k S ↔ S % 2 ^ (2 + k) = T2 k) ∧ (InClass 3 k S ↔ S % 2 ^ (3 + k) = T3 k) := by
  sorry

end OMA.S_oeis_a259663
