import Mathlib

/-!
# Monotonicity of the maximin game value
The question asks whether the zero-sum game value is monotone in each entry
of its payoff matrix. The value is formalized with extended-real supremum
and infimum over the two probability simplices; entrywise domination of
matrices implies domination of their values.

Source: https://mathoverflow.net/questions/63073
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_63073

def simplex (n : ℕ) := {x : Fin n → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

noncomputable def value (n : ℕ) (P : Fin n → Fin n → ℝ) : EReal :=
  ⨆ x : simplex n, ⨅ y : simplex n,
    ((∑ i, ∑ j, x.1 i * P i j * y.1 j : ℝ) : EReal)

theorem main : ∀ (n : ℕ) (P Q : Fin n → Fin n → ℝ),
    (∀ i j, P i j ≤ Q i j) → value n P ≤ value n Q := by sorry

end OMA.S_mo_63073