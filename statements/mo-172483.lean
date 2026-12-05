import Mathlib
/-!
# On simple normality to co-prime bases
Source: https://mathoverflow.net/questions/172483
Do there exist infinitely many rational numbers $0\lt p\lt 1$ which are simply normal to two co-prime bases?
I omit the follow-ups about three or more bases, bases four and five, arbitrary prescribed pairs, and references.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
Digits are indexed from the first fractional digit, using the terminating expansion when available.
Simple normality means that every single digit has limiting frequency equal to the reciprocal of the base.
-/
namespace OMA.S_mo_172483

def digit (x : ℚ) (b n : ℕ) : ℕ :=
  ⌊(b : ℚ) ^ (n + 1) * x⌋₊ % b

def simplyNormal (x : ℚ) (b : ℕ) : Prop :=
  ∀ d : Fin b, Filter.Tendsto
    (fun N : ℕ => (((Finset.range N).filter (fun n => digit x b n = d.val)).card : ℝ) / (N : ℝ))
    Filter.atTop (nhds ((1 : ℝ) / (b : ℝ)))

theorem main :
    Set.Infinite {x : ℚ | 0 < x ∧ x < 1 ∧
      ∃ b c : ℕ, 2 ≤ b ∧ 2 ≤ c ∧ Nat.Coprime b c ∧ simplyNormal x b ∧ simplyNormal x c} := by
  sorry
end OMA.S_mo_172483
