import Mathlib

/-!
# Monotonicity in α of the Fourier transform of α^(-δ) exp(-|x|^α)

Source: https://mathoverflow.net/questions/363667

Credit: Sudharsan Rajendiran

The asker wants to show that, for `δ > 1`, the Fourier transform of
`x ↦ α^(-δ) exp(-|x|^α)` is nonincreasing in `α ∈ (1, 2)` (for `δ = 2` and `α ∈ (0, 2)` they
state this as known, from an earlier question). Differentiating in `α` and expanding the cosine,
they reduce this to the nonnegativity of an explicit Fox-Wright type series, which is the
question as posed. We state the claim that this reduction serves: for every `δ > 1` and every
real `t`, the map `α ↦ α^(-δ) ∫_0^∞ exp(-x^α) cos(x t) dx` is antitone on `(1, 2)`.

Formalization conventions.
* The function is even, so its Fourier transform at `t` is `2 ∫_0^∞ exp(-x^α) cos(x t) dx`;
  the positive constant (and the sign convention of the transform) does not affect
  monotonicity, so we use `∫ x in Set.Ioi 0, exp(-x^α) cos(x t)`.
* `x^α` is `Real.rpow`, and `α^(-δ)` is `α ^ (-δ)` with `Real.rpow`.
* We do not state the intermediate series identity, whose display in the question has
  unclear indexing; the monotonicity claim is the one the series is meant to prove.
-/

namespace OMA.S_mo_363667

/-- `α^(-δ) ∫_0^∞ exp(-x^α) cos(x t) dx` (half the Fourier transform of `α^(-δ) exp(-|x|^α)`). -/
noncomputable def ft (δ t α : ℝ) : ℝ :=
  α ^ (-δ) * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ α)) * Real.cos (x * t)

theorem main :
    ∀ δ : ℝ, 1 < δ → ∀ t : ℝ, AntitoneOn (fun α : ℝ => ft δ t α) (Set.Ioo 1 2) := by
  sorry

end OMA.S_mo_363667
