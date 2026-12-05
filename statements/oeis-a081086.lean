import Mathlib

/-!
# Growth of the partial quotients in OEIS A081086

Source: https://oeis.org/A081086. The fractional remainders are the
continued fractions `[0; a i, a (i + 1), ...]`. A valid sequence has
positive partial quotients and remainders summing to one. "Smallest"
means lexicographically least among the infinite valid sequences.
-/

namespace OMA.S_oeis_a081086

def Valid (a : ℕ → ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ ∃ x : ℕ → ℝ, HasSum x 1 ∧
    ∀ i, 0 < x i ∧ x i < 1 ∧ x i = 1 / ((a i : ℝ) + x (i + 1))

def Earlier (a b : ℕ → ℕ) : Prop :=
  ∃ i, (∀ j < i, a j = b j) ∧ a i < b i

theorem main :
    ∃ a : ℕ → ℕ, Valid a ∧ (∀ b, Valid b → a = b ∨ Earlier a b) ∧
      Filter.Tendsto (fun i => Real.log (a (i + 1) : ℝ) / Real.log (a i : ℝ))
        Filter.atTop (nhds (2 : ℝ)) := by
  sorry

end OMA.S_oeis_a081086
