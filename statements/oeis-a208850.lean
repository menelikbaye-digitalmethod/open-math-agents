import Mathlib

/-!
# A208850: Expansion of phi(q^2) / phi(-q) in powers of q where phi() is a Ramanujan theta function.

Source: https://oeis.org/A208850
Credit: @marcusbuffett

Conjecture (Simon Plouffe, Sep 09 2025), in the formula section of A208850:
  Sum_{k>=0} a(k) / exp(k*Pi) = (1/2)*2^(1/4)*(2+sqrt(2))^(1/2) = A309948.

Ramanujan's theta function is phi(q) = Sum_{m in ℤ} q^(m^2) = 1 + 2 * Sum_{m >= 1} q^(m^2), so
phi(-q) has the coefficients (-1)^n * phi_n and phi(q^2) has the coefficient phi_(n/2) at even
n and 0 at odd n. The power series 1 / phi(-q) is defined recursively from its constant term 1,
as in the formalization of https://oeis.org/A004405 (the expansion of 1 / phi(q)^4, whose
conjecture evaluates the same theta values), and a(n) is the coefficient of q^n in the product
phi(q^2) * (1 / phi(-q)). The conjecture is stated as `HasSum`, so it also asserts that the
series converges.
-/

namespace OMA.S_oeis_a208850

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
noncomputable def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), phiSq k * inv (n - k)

/-- Plouffe's conjecture: Sum_{k >= 0} a(k) / exp(k * Pi) = (1/2) * 2^(1/4) * (2 + sqrt 2)^(1/2). -/
theorem main :
    HasSum (fun k : ℕ => (a k : ℝ) / Real.exp ((k : ℝ) * Real.pi))
      ((1 / 2) * (2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (2 + Real.sqrt 2)) := by
  sorry

end OMA.S_oeis_a208850
