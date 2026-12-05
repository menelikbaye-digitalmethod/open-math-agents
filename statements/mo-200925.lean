import Mathlib

/-!
# Squared matrix size under Wigner normalization
The question asks for intuition for dividing entries by √n. In the special
case of a sign matrix, the sum of squares of the n² normalized entries is
exactly n.

Source: https://mathoverflow.net/questions/200925
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_200925

theorem main : ∀ (n : ℕ) (a : Fin n → Fin n → ℝ), 0 < n →
    (∀ i j, (a i j)^2 = 1) →
    (∑ i : Fin n, ∑ j : Fin n, (a i j / Real.sqrt n)^2) = n := by sorry

end OMA.S_mo_200925