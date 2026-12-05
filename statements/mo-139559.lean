import Mathlib

open scoped BigOperators ENNReal

namespace OMA.S_mo_139559

/-- The first coordinate gives the initial type. There are N individuals of each type. -/
abbrev Population (k N : ℕ) := Fin k × Fin N

/-- The maps are indexed from the oldest generation to the newest. -/
def ancestors {A : Type*} : (t : ℕ) → (Fin t → A → A) → A → A
  | 0, _ => id
  | t + 1, maps => maps 0 ∘ ancestors t (Fin.tail maps)

/-- The average is over independent uniformly sampled parent maps. -/
noncomputable def survival (k N t : ℕ) : ℝ := by
  classical
  exact 𝔼 maps : Fin t → Population k N → Population k N,
    if Function.Surjective (Prod.fst ∘ ancestors t maps) then (1 : ℝ) else 0

noncomputable def expectedFirstLoss (k N : ℕ) : ℝ≥0∞ :=
  ∑' t, ENNReal.ofReal (survival k N t)

/--
https://mathoverflow.net/questions/139559

How large is the expected time until a type first disappears in the iterated
multinomial chain? A generation is sampled by assigning each of the kN
individuals an independent uniform parent from the preceding generation.
Counting their parents' types gives exactly the multinomial update with
probabilities equal to the current type frequencies. The initial product of
finite sets gives N individuals of every type. A type stays extinct after it
disappears, so the sum of the probabilities that all types survive is the
expected first loss time. The statement gives a linear upper bound when at
least two types are present and the infinite waiting time for one type.

This question had no answer on MathOverflow when formalized.
Credit: @mjkang-estrella
-/
theorem main : ∀ k N : ℕ, 0 < k → 0 < N →
    (k = 1 → expectedFirstLoss k N = ∞) ∧
    (1 < k → expectedFirstLoss k N ≤ ((3 * k * N : ℕ) : ℝ≥0∞)) := by
  sorry

end OMA.S_mo_139559
