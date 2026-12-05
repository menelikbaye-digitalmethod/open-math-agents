import Mathlib

/-!
# Monotonicity of the iterated abundancy bounds

Source: https://mathoverflow.net/questions/406096
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For prime p and k at least one, the abundancy of p^k is the sum of
reciprocal powers through k. The proposed iterated upper bounds
form a nondecreasing sequence starting at 2p/(p+1).
-/

namespace OMA.S_mo_406096

noncomputable def abundance (p : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (p⁻¹)^j

noncomputable def bound (p : ℝ) (k n : ℕ) : ℝ :=
  (2*p/(p+1))*(abundance p k*(p/(p+1)))^n

theorem main : ∀ (p : ℝ) (hp : 0 < p) (k : ℕ) (hk : 1 ≤ k),
    Monotone (bound p k) ∧ bound p k 0 = 2*p/(p+1) := by
  sorry

end OMA.S_mo_406096
