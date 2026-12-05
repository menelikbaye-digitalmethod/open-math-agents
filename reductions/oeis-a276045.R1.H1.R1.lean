import OMAReductions.R_oeis_a276045_R1
import Mathlib

-- Reduction oeis-a276045.R1.H1.R1 of step oeis-a276045.R1.H1
-- Credit: @PetrouilFan

/-!
# Divisor-count form of the infinitude step

The step `H1` asks that infinitely many primes `p` have `(2*p+1).divisors.card = 4`.
The parent reduction already proves the upstream bridge `memS`: for prime `q`,
`divisors (q*(2*q+1)).card = 8 ↔ divisors (2*q+1).card = 4`.

`H1` here states the step in divisor-count form on the product `p*(2*p+1)`:
infinitely many primes `p` with `(p*(2*p+1)).divisors.card = 8`. This is the
genuine separable open core. `H2` is the upstream-proved bridge `memS`. The glue
maps the product-form infinite set into the step's set by `Set.Infinite.mono`,
applying `(memS p hp).mp` to each member. Neither hypothesis restates the target
and neither depends on an answer.
-/

namespace OMA.R_oeis_a276045_R1_H1_R1

open Classical
open Set

/-- Open core: infinitely many primes p with d(p(2p+1)) = 8. -/
def H1 : Prop := {p : ℕ | p.Prime ∧ (Nat.divisors (p * (2 * p + 1))).card = 8}.Infinite

/-- Upstream-proved bridge (R1.lean:37 `memS`). -/
def H2 : Prop :=
  ∀ (q : ℕ), q.Prime → (Nat.divisors (q * (2 * q + 1))).card = 8 ↔
    (Nat.divisors (2 * q + 1)).card = 4

theorem main : H1 → H2 → OMA.R_oeis_a276045_R1.H1 := by
  intro hOpen hBridge
  exact hOpen.mono (by
    intro p hp
    exact ⟨hp.1, (OMA.R_oeis_a276045_R1.memS hp.1).mp hp.2⟩)

end OMA.R_oeis_a276045_R1_H1_R1
