import Mathlib

/-!
For the exponential-density convolution in the question, the energy-dependent
part of the logarithm is (N-1) log E - E. This proves its second energy
derivative and its O(1/N) bound when E=Nε. The convolution formula itself is
not part of this statement.

Source: https://mathoverflow.net/questions/236813
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_236813

theorem main : ∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε →
  deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) ((n : ℝ) * ε)
    = -((n : ℝ) - 1) / (((n : ℝ) * ε) ^ 2) ∧
  |deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) ((n : ℝ) * ε)|
    ≤ 1 / ((n : ℝ) * ε ^ 2) := by sorry

end OMA.S_mo_236813