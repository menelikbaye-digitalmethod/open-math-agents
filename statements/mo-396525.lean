import Mathlib

/-!
# Birkhoff-von Neumann with the Caratheodory bound

Source: https://mathoverflow.net/questions/396525

The question recalls that a doubly stochastic matrix is a square matrix with non-negative
entries whose rows and columns each sum to 1, and that combining the Birkhoff-von Neumann
theorem with Caratheodory's theorem shows that every `n × n` doubly stochastic matrix is a
convex combination of at most `(n - 1)^2 + 1` permutation matrices. We state that recalled
result: for every `n` and every real `n × n` doubly stochastic matrix `M` there are `k`
permutations and non-negative weights summing to 1, with `k ≤ (n - 1)^2 + 1` (computed in
the integers), whose weighted sum of permutation matrices is `M`. The question's further
request for estimates of its constants `γ_{n,r}` is not part of this statement.
-/

namespace OMA.S_mo_396525

theorem main : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, 0 ≤ M i j) → (∀ i, ∑ j, M i j = 1) → (∀ j, ∑ i, M i j = 1) →
    ∃ (k : ℕ) (w : Fin k → ℝ) (σ : Fin k → Equiv.Perm (Fin n)),
      (k : ℤ) ≤ ((n : ℤ) - 1) ^ 2 + 1 ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∑ i, w i • (σ i).permMatrix ℝ = M := by
  sorry

end OMA.S_mo_396525
