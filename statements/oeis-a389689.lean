import Mathlib

/-!
# OEIS A389689: longest eventual periods of subtraction games

Source: https://oeis.org/A389689
Credit: Sudharsan Rajendiran

A389689(n) is the length of the longest possible eventual period of the win/lose sequence of a
subtraction game whose subtraction set has largest element n. The entry records the conjecture
that a(38n+1) is superlinear, witnessed by the subtraction sets {n, 8n, 30n+1, 37n+1, 38n+1}
(following Althöfer and Bültermann). We state the conjectured witness claim: the eventual period
P(n) of the subtraction game with set {n, 8n, 30n+1, 37n+1, 38n+1} is superlinear in n, i.e.
P(n)/n tends to infinity. Since a(38n+1) ≥ P(n), this gives the superlinearity of a(38n+1).

Conventions: in the subtraction game with set S (positive integers), a position m ≥ 0 is a win
for the player to move iff some s ∈ S with s ≤ m leads to a losing position m - s. The outcome
predicate W is characterized by IsOutcome S W (unique, by strong induction on m, since all
elements of S are positive). The eventual period of W is the least p > 0 such that
W (m + p) ↔ W m for all large m (it exists since W is determined by its last max S values).
-/

namespace OMA.S_oeis_a389689

/-- The subtraction set {n, 8n, 30n+1, 37n+1, 38n+1}. -/
def S (n : ℕ) : Finset ℕ := {n, 8 * n, 30 * n + 1, 37 * n + 1, 38 * n + 1}

/-- `W` is the win/lose predicate of the subtraction game with subtraction set `T`. -/
def IsOutcome (T : Finset ℕ) (W : ℕ → Prop) : Prop :=
  ∀ m : ℕ, W m ↔ ∃ s ∈ T, s ≤ m ∧ ¬ W (m - s)

/-- The eventual period of a predicate on ℕ. -/
noncomputable def per (W : ℕ → Prop) : ℕ :=
  sInf {p : ℕ | 0 < p ∧ ∃ N : ℕ, ∀ m ≥ N, (W (m + p) ↔ W m)}

theorem main : ∀ W : ℕ → ℕ → Prop, (∀ n : ℕ, 1 ≤ n → IsOutcome (S n) (W n)) →
    Filter.Tendsto (fun n : ℕ => (per (W n) : ℝ) / n) Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a389689
