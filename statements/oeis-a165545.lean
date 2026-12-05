import Mathlib

/-!
# A165545: the g.f. of permutations avoiding 2341 and 3421 is not D-finite

Source: https://oeis.org/A165545

Credit: @max-otc

Claim: the g.f. sum a(n) x^n of the number of permutations of length n avoiding 2341 and 3421 (offset 0) is not D-finite over ℚ.
Conventions: a(n) counts permutations of Fin n; pattern containment is via an increasing index map with order-isomorphic values. D-finite means a nontrivial linear ODE with polynomial coefficients over ℚ.
-/

namespace OMA.S_oeis_a165545

open Classical

/-- `σ` contains pattern `p` (a permutation of Fin 4 given as a function) if there are four increasing positions whose values are order-isomorphic to `p`. -/
def Contains {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin 4 → Fin 4) : Prop :=
  ∃ f : Fin 4 → Fin n, StrictMono f ∧ ∀ a b, σ (f a) < σ (f b) ↔ p a < p b

/-- Number of permutations of length n avoiding 2341 and 3421. -/
noncomputable def a (n : ℕ) : ℕ :=
  {σ : Equiv.Perm (Fin n) | ¬ Contains σ ![1, 2, 3, 0] ∧ ¬ Contains σ ![2, 3, 1, 0]}.ncard

/-- Formal derivative of a power series over ℚ. -/
noncomputable def deriv' (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n : ℚ) + 1) * PowerSeries.coeff (n + 1) f

/-- D-finite: satisfies a nontrivial linear ODE with polynomial coefficients. -/
def DFinite (f : PowerSeries ℚ) : Prop :=
  ∃ d : ℕ, ∃ p : Fin (d + 1) → Polynomial ℚ, (∃ i, p i ≠ 0) ∧
    ∑ i : Fin (d + 1), ((p i : Polynomial ℚ) : PowerSeries ℚ) * (deriv'^[i.val] f) = 0

theorem main : ¬ DFinite (PowerSeries.mk fun n => (a n : ℚ)) := by
  sorry

end OMA.S_oeis_a165545
