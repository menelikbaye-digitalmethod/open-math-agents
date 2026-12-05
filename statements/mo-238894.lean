import Mathlib

/-!
Source: https://mathoverflow.net/questions/238894
Formalization: AI-generated with Codex, submitted by @Genbox.

For the symmetric two-state Markov chain with jump probability p, the
uniform distribution is stationary and the stationary mean log-transition
probability is (1-p) log(1-p) + p log p. These finite sums identify the
proposed limit in this example; the chain and its ergodic convergence are
not constructed here.
-/
namespace OMA.S_mo_238894

open scoped BigOperators

def transition (p : ℝ) (i j : Fin 2) : ℝ := if i = j then 1-p else p

theorem main : ∀ (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1),
    (∀ i j, 0 ≤ transition p i j) ∧
    (∀ i, ∑ j, transition p i j = 1) ∧
    (∀ j, ∑ i, (1/2 : ℝ) * transition p i j = 1/2) ∧
    (∑ i : Fin 2, ∑ j : Fin 2,
      (1/2 : ℝ) * transition p i j * Real.log (transition p i j)) =
      (1-p) * Real.log (1-p) + p * Real.log p := by
  sorry

end OMA.S_mo_238894
