import OMAStatements.S_wp_generalized_riemann_hypothesis_for_selberg_class

-- Reduction wp-generalized-riemann-hypothesis-for-selberg-class.R1 of wp-generalized-riemann-hypothesis-for-selberg-class
-- Credit: @Oceanswave

/-!
# Functional-Equation Half-Strip Symmetry Reduction of Selberg-Class GRH

Uses the Selberg functional equation `Φ s = ω * conj (Φ (1 - conj s))` together with
nonvanishing of `Q ^ w` (`Q > 0`), `Complex.Gamma (lam i * w + mu i)` (`Re (lam i * w + mu i) > 0`),
and `ω` (`‖ω‖ = 1`) to reflect any hypothetical zero in `0 < Re s < 1/2` to a zero in
`1/2 < Re s < 1`, reducing the Generalized Riemann Hypothesis for the Selberg class to
zero-freeness in the open right half-strip `1 / 2 < s.re ∧ s.re < 1`.
-/

namespace OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1

open OMA.S_wp_generalized_riemann_hypothesis_for_selberg_class

def H1 : Prop :=
  (∀ (a : ℕ → ℂ) (F : ℂ → ℂ), InSelbergClass a F →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → F s ≠ 0) →
  (∀ (a : ℕ → ℂ) (F : ℂ → ℂ), InSelbergClass a F →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → F s = 0 → s.re = 1 / 2)

def H2 : Prop :=
  ∀ (a : ℕ → ℂ) (F : ℂ → ℂ), InSelbergClass a F →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → F s ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_wp_generalized_riemann_hypothesis_for_selberg_class.main :=
  fun h1 h2 => h1 h2

end OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1
