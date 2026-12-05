import Mathlib

/-!
# A global chart for the duals of a fixed frame

Source: https://mathoverflow.net/questions/300871

For a real matrix E whose m rows form a frame for ℝⁿ, the question asks
whether the matrices F whose columns form a dual frame, satisfying FE = I,
admit a manifold atlas.

## Formalization notes

In finite-dimensional Euclidean space the frame inequalities are equivalent
to spanning, as used in the source comments. Injectivity of the matrix map
encodes spanning of rows, and injectivity of the transpose encodes spanning
of columns. The set of dual frames has a smooth parametrization by all of
ℝ^(n(m − n)) and a smooth inverse coordinate map on the set, given as the
restriction of a smooth ambient map. Together these give a single global
chart for the embedded manifold.
-/

open scoped Matrix.Norms.Elementwise

namespace OMA.S_mo_300871

theorem main : ∀ (n m : ℕ), n ≤ m →
    ∀ E : Matrix (Fin m) (Fin n) ℝ, Function.Injective (Matrix.toLin' E) →
      ∃ (param : (Fin (n * (m - n)) → ℝ) → Matrix (Fin n) (Fin m) ℝ)
        (coord : Matrix (Fin n) (Fin m) ℝ → (Fin (n * (m - n)) → ℝ)),
        Set.range param =
          {F | F * E = (1 : Matrix (Fin n) (Fin n) ℝ) ∧ Function.Injective (Matrix.toLin' F.transpose)} ∧
        Function.LeftInverse coord param ∧ ContDiff ℝ ⊤ param ∧ ContDiff ℝ ⊤ coord := by
  sorry

end OMA.S_mo_300871
