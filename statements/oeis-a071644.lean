import Mathlib

/-!
# A071644: a(n) = A005148(2^n-1)/8^(n-1).

Source: https://oeis.org/A071644 (and https://oeis.org/A005148 for the underlying sequence)
Credit: @kristianstoyl

The conjecture listed in the entry (comment by the author of the sequence, Benoit Cloitre, 2002):
* Appears to always be an integer. General conjecture: the numbers k such that 8^a is the highest
  power of 2 dividing A005148(k) is the same sequence as numbers k such that k has exactly (a+1)
  1's in its binary representation. Hence this sequence gives the smallest integer of the form
  A005148(k) /8^(n-1).

The statement is the conjunction of three parts:
1. Integrality: for every n >= 1 (the offset of A071644 is 1), 8^(n-1) divides A005148(2^n - 1).
2. The general conjecture: for every k >= 1 and every m >= 0, 8^m is the highest power of 2
   dividing A005148(k) (that is, 8^m divides A005148(k) and 2 * 8^m does not) if and only if k
   has exactly m + 1 ones in its binary representation.
3. The part of the closing remark that concerns indices: for n >= 1, the index 2^n - 1 is the
   least k >= 1 for which A005148(k)/8^(n-1) is an integer.

Conventions (interpretation choices):
- A005148 (offset 0, A005148(0) = 0) is defined by the Shanks-Beukers convolution identity listed
  in the formula section of A005148,
    Sum_{i=0..n} binomial(2n-2i, n-i)^3 * A005148(i) = (1/24) * binomial(2n, n) * (16^n - binomial(2n, n)^2),
  solved for A005148(n) (the coefficient of A005148(n) is binomial(0, 0)^3 = 1). `scaled n` is
  24 * A005148(n), computed in the integers by this recursion, and `A005148 n = scaled n / 24`
  (integer division; it is exact on all computed terms). The name of A005148 and the PARI program
  of A071644 use other descriptions (a series for Pi, coefficients of a product); the convolution
  formula is used because it is an explicit recursion.
- k = 0 is excluded in parts 2 and 3: A005148(0) = 0 is divisible by every power of 2.
- The closing remark of the comment (this sequence gives the smallest integer of the form
  A005148(k)/8^(n-1)) is presented in the entry as a consequence of the general conjecture, not as
  a separate conjecture. As a statement about values it additionally needs that A005148 is
  increasing, which is not part of the conjecture; part 3 states what follows for the indices.
- `weight k` is the number of 1's in the binary representation of k (A000120).

Data check: evaluated in Lean, `A005148` reproduces all 17 DATA terms of A005148 (n = 0..16), and
`A005148 (2^n - 1) / 8^(n-1)` reproduces the DATA terms a(1..4) of A071644 (1, 311, 433380445,
10478887384420274295559) with the literal definition; a(5) and a(6) (indices 31 and 63) were
reproduced with a tabulated version of the same recursion, because the literal recursive
definition takes exponential time.
-/

namespace OMA.S_oeis_a071644

/-- The central binomial coefficient `binomial(2n, n)`. -/
def central (n : ℕ) : ℤ := ((2 * n).choose n : ℕ)

/-- `scaled n = 24 * A005148(n)`, from the Shanks-Beukers convolution
`Sum_{i=0..n} central(n-i)^3 * scaled(i) = central(n) * (16^n - central(n)^2)` with `scaled 0 = 0`. -/
def scaled : (n : ℕ) → ℤ
  | 0 => 0
  | n + 1 =>
      central (n + 1) * (16 ^ (n + 1) - central (n + 1) ^ 2) -
        ∑ i : Fin n, central (n - (i : ℕ)) ^ 3 * scaled ((i : ℕ) + 1)
termination_by n => n
decreasing_by exact Nat.succ_lt_succ i.isLt

/-- OEIS A005148 (offset 0): 0, 1, 47, 2488, 138799, ... -/
def A005148 (n : ℕ) : ℤ := scaled n / 24

/-- The number of 1's in the binary representation of `n` (A000120). -/
def weight (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- Cloitre's conjecture in A071644: integrality of `A005148(2^n-1)/8^(n-1)`, the general
conjecture on the exact power of 2 dividing `A005148(k)`, and minimality of the index `2^n - 1`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → (8 : ℤ) ^ (n - 1) ∣ A005148 (2 ^ n - 1)) ∧
    (∀ k m : ℕ, 1 ≤ k →
      (((8 : ℤ) ^ m ∣ A005148 k ∧ ¬ (2 * (8 : ℤ) ^ m ∣ A005148 k)) ↔ weight k = m + 1)) ∧
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → (8 : ℤ) ^ (n - 1) ∣ A005148 k → 2 ^ n - 1 ≤ k) := by
  sorry

end OMA.S_oeis_a071644
