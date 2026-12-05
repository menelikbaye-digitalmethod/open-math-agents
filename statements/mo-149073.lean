import Mathlib

/-!
# Elements of sl_2(R) that exponentiate to the center of SL_2(R)

The question (update) observes that for `SL(2, R)` the preimage of the center under the
exponential map consists of the matrices
`[[a, b], [-(k^2 π^2 + a^2)/b, -a]]` with `a ∈ ℝ`, `b ∈ ℝ*`, `k ∈ ℕ`.

Formalized here: only the direction "these matrices exponentiate to a central element", and
for `k ≥ 1` (for `k = 0` the matrix is nilpotent and its exponential is `1 + M`, not central,
so `k` has to be positive): the matrix exponential of such a matrix equals `(-1)^k` times the
identity. The converse (that every element of the preimage of the center has this form) and
the generalizations to other Lie groups asked about in the question are NOT formalized.

Source: https://mathoverflow.net/questions/149073
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_149073

theorem main : ∀ (a b : ℝ) (k : ℕ), b ≠ 0 → 1 ≤ k →
    NormedSpace.exp (!![a, b; -((k : ℝ) ^ 2 * Real.pi ^ 2 + a ^ 2) / b, -a] :
        Matrix (Fin 2) (Fin 2) ℝ) =
      ((-1 : ℝ) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by sorry

end OMA.S_mo_149073
