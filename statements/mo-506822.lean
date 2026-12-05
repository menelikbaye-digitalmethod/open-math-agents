import Mathlib

/-!
# Reverse Mathematics and a weak version of Cousin's lemma

Source: https://mathoverflow.net/questions/506822
Credit: @yhay81

The question states Cousin's lemma for the unit interval: for any `Ψ : [0,1] → ℝ⁺` there are
`x₀, …, x_k ∈ [0,1]` such that `⋃_{i ≤ k} B(xᵢ, Ψ(xᵢ))` covers `[0,1]`; and a weaker "Vitali's
principle" (the union only has measure at least `1 - ε`). It asks whether `ACA₀` proves Vitali's
principle for effectively Baire 2 functions, or for `Ψ` with an arithmetical graph.

Stated here: Cousin's lemma itself, for an arbitrary function `Ψ : [0,1] → (0, ∞)`, in ordinary
mathematics (Lean's classical foundations). Balls are open balls in `ℝ`.

Not stated here: Vitali's principle (which follows from Cousin's lemma) and the questions about
provability in `ACA₀` and `ATR₀` for restricted classes of functions.
-/

namespace OMA.S_mo_506822

/-- Cousin's lemma: for every positive function `Ψ` on `[0,1]` finitely many balls
`B(xᵢ, Ψ(xᵢ))` with centres `xᵢ ∈ [0,1]` cover `[0,1]`. -/
theorem main :
    ∀ Ψ : ℝ → ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < Ψ x) →
      ∃ t : Finset ℝ, (↑t ⊆ Set.Icc (0 : ℝ) 1) ∧
        Set.Icc (0 : ℝ) 1 ⊆ ⋃ x ∈ t, Metric.ball x (Ψ x) := by
  sorry

end OMA.S_mo_506822
