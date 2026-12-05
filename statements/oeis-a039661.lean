import Mathlib

/-!
# A039661: Decimal expansion of exp(Pi).

Source: https://oeis.org/A039661
Credit: @marcusbuffett

Conjecture (Simon Plouffe), in the formula section of A039661:
  Equals Sum_{k>=0} A132136(k) / exp(k*Pi).

A132136 (offset 1, data 16, 128, 704, 3072, 11488, ...) is the expansion of -lambda(t + 1) in
powers of the nome q = exp(Pi i t); its formula section gives it as the expansion of
16 * q * (psi(q^2) / phi(-q))^4, where phi(q) = Sum_{m in ℤ} q^(m^2) and
psi(q) = Sum_{k >= 0} q^(k (k+1) / 2) are Ramanujan theta functions, so psi(q^2) =
Sum_{k >= 0} q^(k (k+1)). The coefficients are defined from that formula: those of phi as in
the formalization of https://oeis.org/A004405, those of phi(-q) with the signs (-1)^n, those of
1 / phi(-q) recursively, and the fourth powers and the product as Cauchy products.

The sum in the conjecture runs over the terms in the order listed in A132136 starting from k = 0,
that is over A132136(k + 1) for k ≥ 0 (A132136(0) is not defined, since the offset is 1). With
the offset read literally the sum would be Sum_{n >= 1} A132136(n) / exp(n*Pi) = 1, which is
exp(-Pi) times the stated value. The conjecture is stated as `HasSum`, so it also asserts that
the series converges.
-/

namespace OMA.S_oeis_a039661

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

/-- Coefficient of q^n in psi(q^2) = Sum_{k >= 0} q^(k (k+1)). -/
noncomputable def psiSq (n : ℕ) : ℤ := if ∃ k : ℕ, k * (k + 1) = n then 1 else 0

/-- Cauchy product of two coefficient sequences. -/
def conv (f g : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), f k * g (n - k)

/-- A132136(n), n ≥ 1: the coefficient of q^n in 16 * q * psi(q^2)^4 * (1 / phi(-q))^4. -/
noncomputable def A132136 (n : ℕ) : ℤ :=
  16 * conv (conv (conv psiSq psiSq) (conv psiSq psiSq)) (conv (conv inv inv) (conv inv inv)) (n - 1)

/-- Plouffe's conjecture: exp(Pi) = Sum_{k >= 0} A132136(k + 1) / exp(k * Pi), the k-th listed
term of A132136 being A132136(k + 1). -/
theorem main :
    HasSum (fun k : ℕ => (A132136 (k + 1) : ℝ) / Real.exp ((k : ℝ) * Real.pi))
      (Real.exp Real.pi) := by
  sorry

end OMA.S_oeis_a039661
