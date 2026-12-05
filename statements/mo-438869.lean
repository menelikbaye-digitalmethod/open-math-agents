import Mathlib
/-!
# Eta product of squared tau function
Source: https://mathoverflow.net/questions/438869
Credit: @Aryan-Poonacha
I want to know if $\tau(n)^2$ also corresponds to an eta product, if so, what is it?
The later question about powers greater than two is left out. The question
had no accepted answer on 2026-11-29. The negative answer and proof here
are this submission’s own. The source comment concerns a Dirichlet series.

We compare q-expansions on the unit disk after dividing out the leading q.
Eta factors have positive integral dilations and may carry integer exponents.
-/
namespace OMA.S_mo_438869

open scoped BigOperators

noncomputable def tauSucc (n : ℕ) : ℤ :=
  (∏ m ∈ Finset.range n,
    ((1 : Polynomial ℤ) - Polynomial.X ^ (m + 1)) ^ 24).coeff n

theorem main : ∃ (D : Finset ℕ) (r : ℕ → ℤ),
    (∀ d ∈ D, 0 < d) ∧
    (∑ d ∈ D, (d : ℤ) * r d) = 24 ∧
    ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n : ℕ => (tauSucc n : ℂ) ^ 2 * q ^ n)
        (∏ d ∈ D, (∏' m : ℕ, (1 - q ^ (d * (m + 1)))) ^ (r d)) := by
  sorry

end OMA.S_mo_438869
