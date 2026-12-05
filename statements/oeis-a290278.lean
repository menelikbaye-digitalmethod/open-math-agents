import Mathlib

/-!
# A290278: a(n) = Sum_{k=0..n} (A007953(5*k) - A007953(k)).

Source: https://oeis.org/A290278
Credit: @xor2k

Rémy Sigrist (Jul 25 2017), in the comment section of A290278:
  For b > 1, let d_b be the digital sum in base b: [...]
  - if i and j divides b and k > 0 and 0 <= n <= b^k-1, then
    d_b(i * n) - d_b(j * n) = d_b(j * (b^k-1 - n)) - d_b(i * (b^k-1 - n))
    (this implies the conjecture about the symmetry of A289411),

Conventions:
* Only this item of the comment is stated. The parenthetical remark (that the identity implies the
  symmetry conjecture of A289411) is an implication towards another entry and is left out; the
  neighbouring items of the comment (the sum formula for one divisor, the vanishing sum, the
  functions G(b,i,j)) are separate catalogue items and are not stated here.
* `d b m` is the sum of the base-b digits of m, `(Nat.digits b m).sum`; b > 1 is `2 ≤ b`.
* i and j range over all divisors of b (1 and b included, i = j allowed), k > 0 is `0 < k`, and
  0 <= n <= b^k-1 is `n ≤ b ^ k - 1`, so the natural subtraction `b ^ k - 1 - n` is exact.
* The two differences are taken in ℤ (natural subtraction would truncate).
* The identity does not mention the sequence itself; `a` is defined for the record, offset 0, in ℤ,
  with A007953 = `d 10`: a(n) = G(10,5,1)(n) in the notation of the comment.

Numerical check: a Python copy of `a` gives 0, 4, 3, 6, 4, 6, 3, 4, 0, 0, 4, 12, 15, 22, 24, 30,
31, 36, 36, 40, 39, 42, 40, 42, ... for n = 0, 1, 2, ...; compared with DATA: identical for all 68
terms of the entry. The identity was checked for b = 2..12, all divisors i, j of b, k = 0..3 and
all n ≤ b^k-1 (115585 cases, no failure).
-/

namespace OMA.S_oeis_a290278

/-- d_b(m): the sum of the digits of m in base b. -/
def d (b m : ℕ) : ℕ := (Nat.digits b m).sum

/-- A290278 (offset 0): a(n) = Sum_{k=0..n} (A007953(5*k) - A007953(k)). -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), ((d 10 (5 * k) : ℤ) - (d 10 k : ℤ))

/-- Sigrist's identity for divisors i, j of the base b. -/
theorem main : ∀ b i j k n : ℕ, 2 ≤ b → i ∣ b → j ∣ b → 0 < k → n ≤ b ^ k - 1 →
    (d b (i * n) : ℤ) - (d b (j * n) : ℤ) =
      (d b (j * (b ^ k - 1 - n)) : ℤ) - (d b (i * (b ^ k - 1 - n)) : ℤ) := by
  sorry

end OMA.S_oeis_a290278
