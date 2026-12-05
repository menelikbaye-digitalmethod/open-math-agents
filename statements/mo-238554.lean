import Mathlib

/-!
A family of explicit master integrals for the question: for n ≥ 0 and
positive integer m, the rational integrand xⁿ(exp(-x))ᵐ has integral
n!/mⁿ⁺¹ over (0,∞). This follows from the Gamma integral and gives an
infinite family of examples with rational values.

Source: https://mathoverflow.net/questions/238554
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_238554

open MeasureTheory Set

theorem main : ∀ (n m : ℕ), 0 < m →
    (∫ x : ℝ in Ioi 0, x ^ n * (Real.exp (-x)) ^ m) =
      (n.factorial : ℝ) / (m : ℝ) ^ (n + 1) := by sorry

end OMA.S_mo_238554