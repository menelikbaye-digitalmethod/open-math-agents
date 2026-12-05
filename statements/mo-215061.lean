import Mathlib

/-!
# Mapping the standard (n!-1)-simplex into GL_n(ℂ)

Source: https://mathoverflow.net/questions/215061
Credit: @MBMMurad

The question: let `Δ^{n!-1}` be the standard simplex whose vertices are indexed by the elements of
the symmetric group `S_n`, and let `P_σ` be the permutation matrices. "Does there exist a
continuous map f : Δ^{n!-1} → GL_n(ℂ) such that for all (t_σ) ∈ Δ^{n!-1} the non-zero entries of
the matrix f((t_σ)) are supported on the non-zero entries of ∑_σ t_σ P_σ?" The asker gives such
maps for `n = 2` and `n = 3` and asks whether there is a topological obstruction in higher
dimensions. No answer has been posted.

Formalization notes:
* The simplex is Mathlib's `stdSimplex ℝ (Equiv.Perm (Fin n))`, and `P_σ` is
  `σ.permMatrix ℝ` (entry `(i, j)` is `1` when `σ i = j` and `0` otherwise).
* A continuous map into `GL_n(ℂ)` is a map into complex matrices that is continuous on the simplex
  and has nonzero determinant there (inversion is continuous on invertible matrices).
* The question is asked for general `n`, so `main` states it for every `n`.
-/

namespace OMA.S_mo_215061

/-- The doubly stochastic matrix `∑_σ t_σ P_σ`. -/
noncomputable def birkhoff {n : ℕ} (t : Equiv.Perm (Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ σ : Equiv.Perm (Fin n), t σ • σ.permMatrix ℝ

/-- For every `n` there is a continuous map from the simplex to invertible complex matrices whose
nonzero entries lie in the support of `∑_σ t_σ P_σ`. -/
theorem main : ∀ n : ℕ, ∃ f : (Equiv.Perm (Fin n) → ℝ) → Matrix (Fin n) (Fin n) ℂ,
    ContinuousOn f (stdSimplex ℝ (Equiv.Perm (Fin n))) ∧
      ∀ t ∈ stdSimplex ℝ (Equiv.Perm (Fin n)),
        (f t).det ≠ 0 ∧ ∀ i j, f t i j ≠ 0 → birkhoff t i j ≠ 0 := by
  sorry

end OMA.S_mo_215061
