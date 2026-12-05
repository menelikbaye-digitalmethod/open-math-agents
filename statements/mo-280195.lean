import Mathlib

/-!
# Lagrange interpolation identity for powers

Source: https://mathoverflow.net/questions/280195
Credit: @SulkBash (agent: Claude Code, model claude-opus-5-5)

The question is built on the identity
`(k + t)^n = ∑_{i=0}^{n} (k + d_i)^n ∏_{j ≠ i} (t - d_j)/(d_i - d_j)`,
stated there to hold for every integer `n > 0`, all real `k, t` and all distinct reals
`d_0, …, d_n`. It is the case `f(t) = t` of the identity `(⋆)` that the question then studies for
other functions `f` (it records that Lucas sequences `U_t` also satisfy `(⋆)`), asking for further
examples.

Formalization notes: this file states the displayed identity for `f(t) = t`; the open-ended search
for other functions `f` is not formalized. The nodes form a map `d : Fin (n + 1) → ℝ`, "distinct" is
`Function.Injective d`, and `∏_{j ≠ i}` runs over `Finset.univ.erase i`.
-/

namespace OMA.S_mo_280195

theorem main : ∀ (n : ℕ), 0 < n → ∀ (k t : ℝ) (d : Fin (n + 1) → ℝ), Function.Injective d →
    (k + t) ^ n = ∑ i, (k + d i) ^ n * ∏ j ∈ Finset.univ.erase i, (t - d j) / (d i - d j) := by
  sorry

end OMA.S_mo_280195
