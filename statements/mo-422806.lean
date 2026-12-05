import Mathlib

/-!
# A fixed point for threshold common belief

Source: https://mathoverflow.net/questions/422806

The source asks when there is a proposition `q` equivalent to more than an
`s` fraction of the agents believing `p ∧ q`. Monotonicity of each individual
belief operator is a sufficient condition.

Formalization notes:
* Propositions are sets of worlds. Conjunction is intersection, and
  equivalence is equality of the sets of worlds where the propositions hold.
* The agents form a finite type. A world satisfies threshold belief when some
  set of agents exceeding the strict fractional threshold all believe the proposition there.
* A disproof would give monotone belief operators and a threshold strictly
  between zero and one for which the fixed point equation has no solution.
-/

namespace OMA.S_mo_422806

universe u v

def thresholdBelief {W : Type u} {A : Type v} [Fintype A]
    (belief : A → Set W → Set W) (s : ℝ) (p : Set W) : Set W :=
  {w | ∃ S : Finset A, s * (Fintype.card A : ℝ) < (S.card : ℝ) ∧
    ∀ a ∈ S, w ∈ belief a p}

theorem main :
    ∀ (W : Type u) (A : Type v) [Fintype A] (belief : A → Set W → Set W),
      (∀ a, Monotone (belief a)) → ∀ (s : ℝ), 0 < s → s < 1 →
        ∀ p : Set W, ∃ q : Set W, q = thresholdBelief belief s (p ∩ q) := by
  sorry

end OMA.S_mo_422806
