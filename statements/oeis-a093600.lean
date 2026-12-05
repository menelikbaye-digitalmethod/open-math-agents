import Mathlib

/-!
# OEIS A093600: numerator of Sum_{1<=k<=n, gcd(k,n)=1} 1/k

Source: https://oeis.org/A093600
Credit: Sudharsan Rajendiran

A093600(n) (offset 1) is the numerator of `Sum_{1 ≤ k ≤ n, gcd(k,n) = 1} 1/k`. Let `b(n)` be the
numerator of `Sum_{1 ≤ k ≤ n, gcd(k,n) = 1} 1/k^2`. Thomas Ordowski (Aug 12 2019) conjectured:
if, for some `e > 0`, `n^e` divides `a(n)`, then `n^(e-1)` divides `b(n)`; and it appears that, for
any odd `n`, `n^e | a(n)` if and only if `n^(e-1) | b(n)`. We state both claims (for `n ≥ 1` and
`e > 0`) as a conjunction.

Conventions: the sums are computed in `ℚ` and `num` is the numerator of the reduced fraction (an
integer, positive here); divisibility is in `ℤ`.
-/

namespace OMA.S_oeis_a093600

/-- A093600(n): numerator of the sum of `1/k` over `1 ≤ k ≤ n` coprime to `n`. -/
def a (n : ℕ) : ℤ :=
  (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), (1 : ℚ) / k).num

/-- `b(n)`: numerator of the sum of `1/k^2` over `1 ≤ k ≤ n` coprime to `n`. -/
def b (n : ℕ) : ℤ :=
  (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), (1 : ℚ) / (k : ℚ) ^ 2).num

theorem main :
    (∀ n e : ℕ, 1 ≤ n → 0 < e → (n : ℤ) ^ e ∣ a n → (n : ℤ) ^ (e - 1) ∣ b n) ∧
    (∀ n e : ℕ, 1 ≤ n → Odd n → 0 < e → ((n : ℤ) ^ e ∣ a n ↔ (n : ℤ) ^ (e - 1) ∣ b n)) := by
  sorry

end OMA.S_oeis_a093600
