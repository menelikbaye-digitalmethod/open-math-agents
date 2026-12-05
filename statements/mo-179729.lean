import Mathlib

/-!
# Regularity of the fractional Dirichlet form in Besov / fractional Sobolev space

MathOverflow #179729 considers, for `n ≥ 1` and `β ∈ (0, 2)`, the quadratic form
`E_form u = ∬ ((u x - u y)² / ‖x - y‖^(n + β)) dy dx` on `ℝⁿ` with domain
`F_dom = {u ∈ L²(ℝⁿ) | E_form u < ∞}`, and asks to show that the Dirichlet form `(E_form, F_dom)`
is regular: `C_c(ℝⁿ) ∩ F_dom` is dense in `C_c(ℝⁿ)` in the uniform norm and dense in `F_dom` in
the `√(E_form (u - v) + ‖u - v‖₂²)` metric.

We formalize both density assertions for every `n : ℕ` with `1 ≤ n` and every `β : ℝ` with
`0 < β` and `β < 2` on `EuclideanSpace ℝ (Fin n)` with Lebesgue measure `volume`.

Source: https://mathoverflow.net/questions/179729
-/

namespace OMA.S_mo_179729

open MeasureTheory
open scoped ENNReal

noncomputable def E_form (n : ℕ) (β : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y,
    ENNReal.ofReal ((u x - u y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + β)) ∂volume ∂volume

def F_dom (n : ℕ) (β : ℝ) : Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {u | MemLp u 2 volume ∧ E_form n β u < ⊤}

theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ (β : ℝ), 0 < β → β < 2 →
      (∀ (f : EuclideanSpace ℝ (Fin n) → ℝ),
        HasCompactSupport f → Continuous f → ∀ ε : ℝ, 0 < ε →
          ∃ v ∈ F_dom n β, HasCompactSupport v ∧ Continuous v ∧ ∀ x, |f x - v x| < ε) ∧
      (∀ u ∈ F_dom n β, ∀ ε : ℝ, 0 < ε →
        ∃ v ∈ F_dom n β, HasCompactSupport v ∧ Continuous v ∧
          E_form n β (u - v) +
            ∫⁻ x, ENNReal.ofReal ((u x - v x) ^ 2) ∂volume < ENNReal.ofReal (ε ^ 2)) := by
  sorry

end OMA.S_mo_179729
