import Mathlib

/-!
# Minkowski isometries

Source: https://mathoverflow.net/questions/314403
Credit: @thomasfredrickson

Known result: user25309 answered this in a comment on the question (if the interval squared is
used, the answer is yes), and Igor Khavkine added that the resulting group is the Poincare group,
the semidirect product of translations and Lorentz transformations.
https://mathoverflow.net/questions/314403

The question: O'Neill's Theorem 1.7 says every isometry of Euclidean space is uniquely a
translation composed with a linear map. With the relativistic interval
`I(x,y) = sqrt(sum_i (x_i - y_i)^2 - c^2 (x_n - y_n)^2)`, does every Minkowskian isometry
(`I(phi x, phi y) = I(x, y)` for all `x, y`) decompose uniquely as a translation `T'` composed
with a linear map `psi'`, the latter given by a Lorentz matrix?

Formalization notes:
* Space-time is `Fin (n + 1) → ℝ`: the coordinates `0, ..., n - 1` are space, the last
  coordinate `n` is time, as in the source formula (the sum runs over the space coordinates).
  Any `n` is allowed. The speed of light is any `c > 0`.
* `Q v = sum_{i < n} v_i^2 - c^2 v_n^2` is the interval squared. The source's square root is
  undefined over ℝ when `Q < 0`, so the interval is taken as the principal complex square root
  `I(x, y) = (Q (x - y) : ℂ) ^ (1/2)`. That root is injective on real numbers, so preserving `I`
  is the same as preserving `Q (x - y)`, the reading in the comments.
* A translation is `x ↦ x + a`; `T ∘ psi` is `x ↦ psi x + a`. The answer asserts existence of
  `a` and a linear `psi` with `phi x = psi x + a` for all `x`, uniqueness of the pair `(a, psi)`,
  and that `psi` is a Lorentz map: it preserves `Q`, i.e. its matrix `Λ` satisfies
  `Λᵀ η Λ = η` with `η = diag(1, ..., 1, -c^2)`.
-/

namespace OMA.S_mo_314403

/-- The interval squared on `ℝ^(n+1)`: the last coordinate is time. -/
noncomputable def Q (n : ℕ) (c : ℝ) (v : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, v (Fin.castSucc i) ^ 2 - c ^ 2 * v (Fin.last n) ^ 2

/-- The relativistic interval `I(x, y) = sqrt(Q(x - y))`, with the principal complex square
root so that it is defined for timelike pairs as well. -/
noncomputable def I (n : ℕ) (c : ℝ) (x y : Fin (n + 1) → ℝ) : ℂ :=
  ((Q n c (x - y) : ℝ) : ℂ) ^ (1 / 2 : ℂ)

theorem main : ∀ (n : ℕ) (c : ℝ), 0 < c →
    ∀ φ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ),
      (∀ x y, I n c (φ x) (φ y) = I n c x y) →
      ∃ (a : Fin (n + 1) → ℝ) (ψ : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)),
        (∀ x, φ x = ψ x + a) ∧
        (∀ v, Q n c (ψ v) = Q n c v) ∧
        (∀ (a' : Fin (n + 1) → ℝ) (ψ' : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)),
          (∀ x, φ x = ψ' x + a') → a' = a ∧ ψ' = ψ) := by
  sorry

end OMA.S_mo_314403
