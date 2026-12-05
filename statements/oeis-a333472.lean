import Mathlib

/-!
# Bala's supercongruences for A333472

Source: https://oeis.org/A333472
Conjecture: Peter Bala

A333472 is a(n) = [x^n] (c(x/(1 + x)))^n, where c(x) = (1 - sqrt(1 - 4x))/(2x) is the Catalan
generating function. Bala's entry: we conjecture that a(n p^k) == a(n p^(k-1)) (mod p^(2k)) for
prime p >= 5 and positive integers n and k; more generally, for any positive integer r and any
integer s, the sequence a(r,s;n) := [x^(r n)] (c(x/(1 + x)))^(s n) also satisfies these
congruences.

The series are taken over `ℤ`: `c = Σ catalan n x^n`, `F = c(x/(1 + x))` with `x/(1 + x)` written
as `X * invOfUnit (1 + X) 1`, and for `m < 0` the power `F^m` is `(F⁻¹)^(-m)`, where
`F⁻¹ = invOfUnit F 1` (as `F(0) = 1`). The definitions follow the Apache-2.0 formalization of
Wentao Li (github.com/VictorLiwentao/fc-palomar-proofs, `OeisA333472`).
-/

namespace OMA.S_oeis_a333472

open PowerSeries

/-- The Catalan generating function `c(x) = Σ C_n x^n` over `ℤ`. -/
noncomputable def c : PowerSeries ℤ := PowerSeries.mk fun n => (catalan n : ℤ)

/-- `F(x) = c(x/(1+x))`. -/
noncomputable def F : PowerSeries ℤ := c.subst (X * invOfUnit (1 + X) 1 : PowerSeries ℤ)

/-- The integer power `F(x)^m` for `m ∈ ℤ`; for `m < 0` it is `(F⁻¹)^(-m)`. -/
noncomputable def Fzpow (m : ℤ) : PowerSeries ℤ :=
  if 0 ≤ m then F ^ m.toNat else invOfUnit F 1 ^ m.natAbs

/-- Bala's `a(r,s;n) = [x^(rn)] F(x)^(sn)`. -/
noncomputable def a (r : ℕ) (s : ℤ) (n : ℕ) : ℤ := coeff (r * n) (Fzpow (s * n))

/-- A333472: `a(n) = [x^n] c(x/(1+x))^n`. -/
noncomputable def A333472 (n : ℕ) : ℤ := coeff n (F ^ n)

/-- **Bala's conjectures**: for every prime `p ≥ 5` and all positive `n`, `k`,
`a(n p^k) ≡ a(n p^(k-1)) (mod p^(2k))`, and the same holds for `a(r,s;·)` for every positive
integer `r` and every integer `s`. -/
theorem main :
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n k : ℕ, 0 < n → 0 < k →
      (p : ℤ) ^ (2 * k) ∣ A333472 (n * p ^ k) - A333472 (n * p ^ (k - 1))) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ r : ℕ, 0 < r → ∀ s : ℤ, ∀ n k : ℕ, 0 < n → 0 < k →
      (p : ℤ) ^ (2 * k) ∣ a r s (n * p ^ k) - a r s (n * p ^ (k - 1))) := by
  sorry

end OMA.S_oeis_a333472
