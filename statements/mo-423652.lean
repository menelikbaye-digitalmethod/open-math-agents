import Mathlib

/-!
# Two conjectures for primes p = 1 (mod 8)

Source: https://mathoverflow.net/questions/423652
Credit: @JeremyDevs

Question (MathOverflow 423652, Zhi-Wei Sun, 2022). Conjecture 1. For any prime `p ≡ 1 (mod 8)`,
`∏_{1 ≤ i,j ≤ (p-1)/2, p ∤ i^2+6ij+j^2} (i^2+6ij+j^2) ≡ -2^{(p-1)/4} (mod p)` (1) and the same
congruence holds with `i^2 - 6ij + j^2` (2). Conjecture 2. Let `p ≡ 1 (mod 8)` be a prime and
write `p = x^2 + 2y^2` with `x, y ∈ ℤ` and `x ≡ 1 (mod 4)`. Then
`∏_{1 ≤ i,j ≤ (p-1)/2, p ∤ i^2+4ij+2j^2} (i^2+4ij+2j^2) ≡ (-1)^{(x+3)/4} 2^{(p-1)/4} (mod p)` (3)
and the same congruence holds with `i^2 - 4ij + 2j^2` (4).

`main` states both conjectures.

Conventions:
* `P p b c` is the product of the values `i^2 + b i j + c j^2` not divisible by `p` over
  `1 ≤ i, j ≤ (p-1)/2` (the excluded factors are replaced by `1`).
* For `x ≡ 1 (mod 4)` the sign `(-1)^{(x+3)/4}` is `1` if `8 ∣ x + 3` and `-1` otherwise.
-/

namespace OMA.S_mo_423652

/-- The product of the values `i^2 + b i j + c j^2` prime to `p`, for `1 ≤ i, j ≤ (p-1)/2`. -/
def P (p : ℕ) (b c : ℤ) : ℤ :=
  ∏ i ∈ Finset.Icc 1 ((p - 1) / 2), ∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
    if (p : ℤ) ∣ (i : ℤ) ^ 2 + b * i * j + c * (j : ℤ) ^ 2 then 1
    else (i : ℤ) ^ 2 + b * i * j + c * (j : ℤ) ^ 2

/-- Sun's two conjectures on products of binary quadratic forms modulo primes `p ≡ 1 (mod 8)`. -/
theorem main : ∀ p : ℕ, p.Prime → p % 8 = 1 →
    (P p 6 1 ≡ -2 ^ ((p - 1) / 4) [ZMOD p] ∧ P p (-6) 1 ≡ -2 ^ ((p - 1) / 4) [ZMOD p]) ∧
    ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 2 * y ^ 2 → x % 4 = 1 →
      P p 4 2 ≡ (if (x + 3) % 8 = 0 then 1 else -1) * 2 ^ ((p - 1) / 4) [ZMOD p] ∧
      P p (-4) 2 ≡ (if (x + 3) % 8 = 0 then 1 else -1) * 2 ^ ((p - 1) / 4) [ZMOD p] := by
  sorry

end OMA.S_mo_423652
