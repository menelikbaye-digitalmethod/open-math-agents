import Mathlib

/-!
# Trace of a real Gram matrix

For the Gram matrix appearing in the Wishart question, its trace is the sum
of squared entries of the data matrix and is nonnegative. This deterministic
identity does not establish the requested limiting expectations.

Source: https://mathoverflow.net/questions/423906
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_423906

open Matrix

theorem main : ∀ (n d : ℕ) (X : Matrix (Fin n) (Fin d) ℝ),
    (X.transpose * X).trace = ∑ j, ∑ i, (X i j)^2 ∧
    0 ≤ (X.transpose * X).trace := by sorry

end OMA.S_mo_423906