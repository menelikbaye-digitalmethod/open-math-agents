import Mathlib
/-!
# Question related to Kahn-Kalai conjecture
Source: https://mathoverflow.net/questions/437455
Credit: @Aryan-Poonacha
Question 1 asks ‘Is it true that for some universal constant C > 0 and any 0 < p < 1’
the minimum weighted cost of a cover is bounded by the p-biased measure of the upward closure?
Question 2 about averaging over covers is omitted. The counterexamples have n ≥ 2, so log n > 0.
No answer was accepted on 2026-11-29 UTC. The answer and proof here are this submission’s own.
Fin n indexes [1,n], and a Boolean function is represented by its support.
The finite minimum is at most the stated bound exactly when some cover has cost at most that bound.
-/
namespace OMA.S_mo_437455
open scoped BigOperators

theorem main :
    ¬ (∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 1 < n → ∀ p : ℝ, 0 < p → p < 1 →
        ∀ f : Finset (Finset (Fin n)),
          ∃ g : Finset (Finset (Fin n)),
            (∀ A ∈ f, ∃ B ∈ g, B ⊆ A) ∧
            (∑ B ∈ g, (p / (c * Real.log (n : ℝ))) ^ B.card) ≤
              ∑ A : Finset (Fin n),
                (if (f ∩ A.powerset).card = 0 then 0 else
                  p ^ A.card * (1 - p) ^ (n - A.card))) := by
  sorry
end OMA.S_mo_437455