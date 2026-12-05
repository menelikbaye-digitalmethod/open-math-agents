import Mathlib

/-!
# Possible numbers of integer points that an `n`-by-`n` square can cover

Source: https://mathoverflow.net/questions/508744 (asked by Haoran Chen)

For a positive integer `n`, let `E` be the set of all numbers of integer points that an
`n`-by-`n` square in the plane can cover. The question guesses that
`E = [n^2, n(n+1)] ∪ {(n+1)^2}`.

Formalization notes:
* An `n`-by-`n` square is a closed square of side `n` in any position: the image of `[0,n]^2`
  under the rotation by an angle `θ` followed by the translation by `(c₁, c₂)`, i.e. the set of
  points `(c₁ + v₁ cos θ - v₂ sin θ, c₂ + v₁ sin θ + v₂ cos θ)` with `v₁, v₂ ∈ [0, n]`.
* The number of integer points covered is the cardinality of the set of `(a, b) ∈ ℤ × ℤ` lying
  in the square.
* `main` is the guessed description of `E`, for every `n ≥ 1`.
-/

namespace OMA.S_mo_508744

/-- The integer points covered by the `n`-by-`n` square with corner `(c₁, c₂)` and angle `θ`. -/
def covered (n : ℕ) (c₁ c₂ θ : ℝ) : Set (ℤ × ℤ) :=
  {p | ∃ v₁ ∈ Set.Icc (0 : ℝ) n, ∃ v₂ ∈ Set.Icc (0 : ℝ) n,
    (p.1 : ℝ) = c₁ + v₁ * Real.cos θ - v₂ * Real.sin θ ∧
    (p.2 : ℝ) = c₂ + v₁ * Real.sin θ + v₂ * Real.cos θ}

/-- The guess: the possible numbers of covered integer points are exactly
`[n^2, n(n+1)] ∪ {(n+1)^2}`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    {k : ℕ | ∃ c₁ c₂ θ : ℝ, (covered n c₁ c₂ θ).ncard = k} =
      Set.Icc (n ^ 2) (n * (n + 1)) ∪ {(n + 1) ^ 2} := by
  sorry

end OMA.S_mo_508744
