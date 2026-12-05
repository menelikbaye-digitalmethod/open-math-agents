import OMAReductions.R_oeis_a000928_R1
import Mathlib

-- Reduction oeis-a000928.R1.H1.R1 of step oeis-a000928.R1.H1
-- Credit: @PetrouilFan

/-!
# Cardinality form of the even factorial-moment step

The step's denominator is the prime counting function `Nat.primeCounting x`.
By the upstream-proved `primeCounting_eq_card` of the parent reduction
(R1.lean:82), this equals the cardinality of the primes in `Finset.range (x+1)`.

`H1` states the even factorial-moment convergence with that finite-cardinality
denominator; it is the genuine open core. `H2` is the upstream-proved bridge.
The glue rewrites the step's denominator with the bridge and uses `Tendsto.congr'`.
Neither hypothesis restates the target and neither depends on an answer.
-/

namespace OMA.R_oeis_a000928_R1_H1_R1

open Filter Set
open scoped Topology

/-- Open core: even factorial moments with the finite-cardinality denominator. -/
def H1 : Prop := ∀ r : ℕ, 0 < r → Even r →
  Tendsto (fun x : ℕ =>
    (∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
      ((((Finset.Icc 2 (p - 3)).filter fun k =>
        Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card.choose r : ℕ) : ℝ)) /
      (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ))
    atTop (𝓝 ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ)))

/-- Upstream-proved bridge (R1.lean:82 `primeCounting_eq_card`). -/
def H2 : Prop := ∀ x : ℕ,
  Nat.primeCounting x = ((Finset.range (x + 1)).filter Nat.Prime).card

theorem main : H1 → H2 → OMA.R_oeis_a000928_R1.H1 := by
  intro hOpen hBridge r hr he
  have hOpen' := hOpen r hr he
  refine hOpen'.congr' ?_
  filter_upwards [] with x
  rw [hBridge x]

end OMA.R_oeis_a000928_R1_H1_R1
