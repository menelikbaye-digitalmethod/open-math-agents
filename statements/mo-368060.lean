import Mathlib

/-!
# A simple proof of non-convergence of a sequence

Source: https://mathoverflow.net/questions/368060
Credit: @artnoage

The source claims: if a_n = sum_{j=1}^m c_j alpha_j^n with distinct unimodular
complex numbers alpha_j, then a_n cannot converge to 0.  Modelling choices: the
coefficients must not all vanish (otherwise a_n = 0 and the claim is false), so
we assume some c_j is nonzero; m is arbitrary (indices are Fin m), and the
statement is that the sequence does not tend to 0.
-/

namespace OMA.S_mo_368060

theorem main : ∀ (m : ℕ) (c α : Fin m → ℂ), Function.Injective α →
    (∀ j, ‖α j‖ = 1) → (∃ j, c j ≠ 0) →
    ¬ Filter.Tendsto (fun n : ℕ => ∑ j, c j * α j ^ n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_368060
