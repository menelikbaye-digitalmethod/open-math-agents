import Mathlib

/-!
# A174968: Decimal expansion of (1 + sqrt(2))/2.

Source: https://oeis.org/A174968
Credit: @marcusbuffett

Conjecture (Simon Plouffe, Sep 09 2025), in the formula section of A174968:
  Equals Sum_{k>=0} A131126(k) / exp(k*Pi).

A131126 is the expansion of (phi(q^2) / phi(-q))^2 in powers of q, phi() being Ramanujan's theta
function phi(q) = Sum_{m in ℤ} q^(m^2) = 1 + 2 * Sum_{m >= 1} q^(m^2). It is defined below as the
square (Cauchy product with itself) of the series of phi(q^2) / phi(-q) (A208850), with phi(-q)
having the coefficients (-1)^n * phi_n, phi(q^2) the coefficient phi_(n/2) at even n and 0 at
odd n, and 1 / phi(-q) defined recursively from its constant term 1, as in the formalization of
https://oeis.org/A004405. The conjecture is stated as `HasSum`, so it also asserts that the
series converges.
-/

namespace OMA.S_oeis_a174968

open Classical

/-- Coefficient of q^n in phi(q) = 1 + 2 * Sum_{m >= 1} q^(m^2). -/
noncomputable def theta3Coeff (n : ℕ) : ℤ :=
  if n = 0 then 1 else if IsSquare n then 2 else 0

/-- Coefficient of q^n in phi(-q). -/
noncomputable def phiNeg (n : ℕ) : ℤ := (-1) ^ n * theta3Coeff n

/-- Coefficient of q^n in 1 / phi(-q), defined recursively since phiNeg 0 = 1. -/
noncomputable def inv : ℕ → ℤ
  | 0 => 1
  | n + 1 => - ∑ k : Fin (n + 1), inv k.1 * phiNeg (n + 1 - k.1)

/-- Coefficient of q^n in phi(q^2). -/
noncomputable def phiSq (n : ℕ) : ℤ := if n % 2 = 0 then theta3Coeff (n / 2) else 0

/-- A208850(n): the coefficient of q^n in phi(q^2) / phi(-q). -/
noncomputable def A208850 (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), phiSq k * inv (n - k)

/-- A131126(n): the coefficient of q^n in (phi(q^2) / phi(-q))^2. -/
noncomputable def A131126 (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), A208850 k * A208850 (n - k)

/-- Plouffe's conjecture: (1 + sqrt 2) / 2 = Sum_{k >= 0} A131126(k) / exp(k * Pi). -/
theorem main :
    HasSum (fun k : ℕ => (A131126 k : ℝ) / Real.exp ((k : ℝ) * Real.pi))
      ((1 + Real.sqrt 2) / 2) := by
  sorry

end OMA.S_oeis_a174968
