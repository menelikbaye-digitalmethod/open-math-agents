import Mathlib

/-!
# Riemann-sum error N^(-3) for x₁⁴/|x|⁴ times a radial cut-off in ℝ³

Source: https://mathoverflow.net/questions/204500
Credit: Sudharsan Rajendiran

Let Ψ be a smooth radial cut-off on ℝ³ with Ψ(0) = 1 and Ψ(x) = 0 for |x| > 1, and let
f(x) = x₁⁴/|x|⁴ · Ψ(x) with f(0) = 0. The asker asks for the best exponent s such that
|∫ f - N⁻³ Σ_{k ∈ ℤ³} f(k/N)| ≤ C_s N^(-s), and reports that numerically s = 3, with no doubt
(the error behaves like C/N³); they can prove the bound for every s < 3 only. We state that the best
exponent is 3: the error is O(N^(-3)), and it is not O(N^(-s)) for any s > 3.

Formalisation conventions:
* ℝ³ is Fin 3 → ℝ with Lebesgue measure; |x|² is written as x₀² + x₁² + x₂² (the first coordinate
  x₁ of the question is index 0).
* Smooth means C^∞; radial means Ψ x = Ψ y whenever |x| = |y|.
* The lattice sum is a tsum over k : Fin 3 → ℤ (only finitely many terms are nonzero); N ranges over
  positive integers.
-/

namespace OMA.S_mo_204500

open scoped ContDiff

/-- The squared Euclidean norm on ℝ³. -/
def nsq (x : Fin 3 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

/-- f(x) = x₁⁴/|x|⁴ · Ψ(x), with f(0) = 0. -/
noncomputable def f (Ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  if x = 0 then 0 else x 0 ^ 4 / nsq x ^ 2 * Ψ x

/-- The Riemann-sum error ∫ f - N⁻³ Σ_{k ∈ ℤ³} f(k/N). -/
noncomputable def err (Ψ : (Fin 3 → ℝ) → ℝ) (N : ℕ) : ℝ :=
  (∫ x, f Ψ x) - (1 / (N : ℝ) ^ 3) * ∑' k : Fin 3 → ℤ, f Ψ (fun i => (k i : ℝ) / N)

theorem main :
    ∀ Ψ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ Ψ → (∀ x y, nsq x = nsq y → Ψ x = Ψ y) →
      Ψ 0 = 1 → (∀ x, 1 < nsq x → Ψ x = 0) →
      (∃ K : ℝ, ∀ N : ℕ, 1 ≤ N → |err Ψ N| ≤ K / (N : ℝ) ^ 3) ∧
      ∀ s : ℝ, 3 < s → ¬ ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N → |err Ψ N| ≤ K / (N : ℝ) ^ s := by
  sorry

end OMA.S_mo_204500
