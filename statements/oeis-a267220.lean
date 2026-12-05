import Mathlib

/-!
# OEIS A267220: expansion of exp( Sum_{n >= 1} A005259(n) x^n / n )

Source: https://oeis.org/A267220
Credit: Sudharsan Rajendiran

A267220 is the expansion of `A(x) = exp( Sum_{n >= 1} A005259(n) x^n / n )`, where A005259 are the
Apery numbers `Sum_{k=0..n} binomial(n,k)^2 binomial(n+k,k)^2`. Let
`F(x) = x / (series reversion of x A(x))`. Peter Bala conjectured (Oct 2024): for every integer `m`,
with `u_m(n) = [x^n] A(x)^(m n)` and `v_m(n) = [x^n] F(x)^(m n)`, the supercongruences
`u_m(n p^r) ≡ u_m(n p^(r-1)) (mod p^(2r))` and `v_m(n p^r) ≡ v_m(n p^(r-1)) (mod p^(2r))` hold
for all primes `p ≥ 5` and positive integers `n` and `r`. We state both.

Conventions: series are in `ℚ⟦X⟧`. `A` is characterized by `constantCoeff A = 1` and the
log-derivative equation `X A' = A * Sum_{n >= 1} A005259(n) X^n`, which determines it uniquely.
If `R` is the compositional inverse of `x A(x)` then `F = x / R` satisfies `A(x / F(x)) = F(x)`;
conversely this equation with `constantCoeff F = 1` determines `F` uniquely (the coefficient of
`x^k` on the right depends only on coefficients of `F` below `k`), so `F` is characterized by it
(written with `PowerSeries.subst`). Negative powers are powers of the inverse series (`zpowS`).
The values `u_m(n)`, `v_m(n)` are integers (A and F have integer coefficients), and a congruence
`s ≡ t (mod N)` is stated as `s - t = N z` for an integer `z`.
-/

namespace OMA.S_oeis_a267220

/-- The Apery numbers A005259. -/
def apery (n : ℕ) : ℚ := ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ) ^ 2)

/-- Integer powers of a power series (negative exponents use the inverse series). -/
noncomputable def zpowS (G : PowerSeries ℚ) (e : ℤ) : PowerSeries ℚ :=
  if 0 ≤ e then G ^ e.toNat else G⁻¹ ^ (-e).toNat

/-- `S ≡ T (mod N)` for rationals that are integers: `S - T = N z` with `z ∈ ℤ`. -/
def Cong (S T : ℚ) (N : ℕ) : Prop := ∃ z : ℤ, S - T = (N : ℚ) * z

open PowerSeries in
theorem main : ∀ A F : PowerSeries ℚ,
    constantCoeff A = 1 →
    X * derivative ℚ A = A * mk (fun k => if k = 0 then 0 else apery k) →
    constantCoeff F = 1 → F = PowerSeries.subst (X * F⁻¹) A →
    ∀ m : ℤ, ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 0 < n → 0 < r →
      Cong (coeff (n * p ^ r) (zpowS A (m * (n * p ^ r : ℕ))))
          (coeff (n * p ^ (r - 1)) (zpowS A (m * (n * p ^ (r - 1) : ℕ)))) (p ^ (2 * r)) ∧
        Cong (coeff (n * p ^ r) (zpowS F (m * (n * p ^ r : ℕ))))
          (coeff (n * p ^ (r - 1)) (zpowS F (m * (n * p ^ (r - 1) : ℕ)))) (p ^ (2 * r)) := by
  sorry

end OMA.S_oeis_a267220
