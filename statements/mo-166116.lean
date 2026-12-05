import Mathlib

/-!
# Nonuniqueness of a bounded rank factorization

For the one-by-one observation C = 1 with inner dimension 2, the two
factorizations (u,u) and (u,v), where u = (1,0) and v = (1,1), have all
entries in [-1,1]. They are not related by a shared rotation followed by a
single nonzero scalar on one factor and its reciprocal on the other: the
last assertion rules out even an arbitrary common transformed row q. This
is a restricted nonuniqueness example for the question.

Source: https://mathoverflow.net/questions/166116
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_166116

def u : Fin 2 → ℝ := ![1, 0]
def v : Fin 2 → ℝ := ![1, 1]

theorem main : (∀ i, |u i| ≤ 1 ∧ |v i| ≤ 1) ∧
    (∑ i, u i * u i) = (∑ i, u i * v i) ∧
    ¬ ∃ s : ℝ, s ≠ 0 ∧ ∃ q : Fin 2 → ℝ,
      (∀ i, u i = s * q i) ∧ (∀ i, v i = s⁻¹ * q i) := by sorry

end OMA.S_mo_166116