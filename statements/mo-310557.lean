import Mathlib

/-!
# Injectivity of product functions on natural number sequences

Source: https://mathoverflow.net/questions/310557
Credit: @artnoage

Sequences are strictly increasing maps `a : ℕ → ℕ` with `2 ≤ a 0` (indexed from 0).
`f k a = ∏' i, a_i^k / (a_i^k - 1)`; the question asks whether `a ↦ (f k a)_{k ≥ 2}` is injective.
Modelling: the index set is shifted to start at 0; the sequence `a` is strictly increasing with `a 0 ≥ 2`;
the infinite product is Mathlib's `tprod` (for these sequences it is unconditionally convergent, since
the logarithms are summable), and injectivity is stated as: equal `f k` for all `k ≥ 2` implies `a = b`.
-/

namespace OMA.S_mo_310557

noncomputable def f (k : ℕ) (a : ℕ → ℕ) : ℝ := ∏' i, ((a i : ℝ) ^ k / ((a i : ℝ) ^ k - 1))

theorem main : ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b → 2 ≤ a 0 → 2 ≤ b 0 →
    (∀ k : ℕ, 2 ≤ k → f k a = f k b) → a = b := by
  sorry

end OMA.S_mo_310557
