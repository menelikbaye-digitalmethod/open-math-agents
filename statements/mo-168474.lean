import Mathlib

/-!
# A signed kernel vector for an all-ones circulant matrix

For every n ≥ 2, the all-ones n×n matrix is a 0–1 circulant matrix and
has a nonzero kernel vector with entries in {-1,0,1}. This gives a family
of positive instances of the kernel-existence problem in the question.

Source: https://mathoverflow.net/questions/168474
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_168474

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ v : Fin n → ℤ,
    v ≠ 0 ∧ (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧
    (∀ i : Fin n, ∑ j : Fin n, (1 : ℤ) * v j = 0) := by sorry

end OMA.S_mo_168474