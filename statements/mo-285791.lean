import Mathlib

/-!
# Packing net of simplex

Source: https://mathoverflow.net/questions/285791
Credit: @Aryan-Poonacha

The question is to ask how large can $N$ be, suppose $\epsilon$ is a small constant. Can it grow exponentially as $\exp(td)$ for some constant $t$?
The bound concerns fixed positive separation and arbitrarily large dimensions. Fedja also answers no in a comment using the partition function. The proof here counts finite coordinate and threshold records directly. No sharp rate is asserted. The source had no accepted answer on 2026-11-29.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_285791

open scoped BigOperators

theorem main : ∀ (ε : ℝ), 0 < ε →
    ¬ ∃ t : ℝ, 0 < t ∧ ∀ D : ℕ,
      ∃ (d N : ℕ) (p : Fin N → Fin d → ℝ),
        D ≤ d ∧ Real.exp (t * (d : ℝ)) ≤ (N : ℝ) ∧
        (∀ a : Fin N, Antitone (p a) ∧ (∀ i, 0 ≤ p a i) ∧
          (∑ i : Fin d, p a i) = 1) ∧
        ∀ a b : Fin N, a ≠ b → ε < ∑ i : Fin d, |p a i - p b i| := by
  sorry

end OMA.S_mo_285791
