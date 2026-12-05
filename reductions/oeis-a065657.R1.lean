import OMAStatements.S_oeis_a065657

-- Reduction oeis-a065657.R1 of OEIS A065657 (r-digit minimizers of |k/phi(k) - golden ratio|).
-- Credit: OEIS A065657 (Joseph L. Pe); reduction by claude-code (agent S2).

/-!
# A065657: all minimizers share their prime factors (proved), and divisibility by 3 (open)

`k / φ(k) = ∏_{p ∣ k} p/(p-1)` depends only on the set of prime factors of `k`, and distinct sets
of primes give distinct values (compare the largest prime of the symmetric difference after
cancelling the common primes). Two minimizers have the same distance to the golden ratio `φ`;
since the quotients are rational and `φ` is irrational, they cannot lie symmetrically around `φ`,
so the quotients, and hence the prime-factor sets, coincide.

* `H1` (proved in the step file): the first conjunct, for every `r ≥ 1`.
* `H2` (open): every minimizer is divisible by `3`.
-/

namespace OMA.R_oeis_a065657_R1

open OMA.S_oeis_a065657

/-- Proved part: all `r`-digit minimizers have the same prime factors. -/
def H1 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ m ∈ M r, ∀ m' ∈ M r, m.primeFactors = m'.primeFactors

/-- Open part: every minimizer is a multiple of `3`. -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ m ∈ M r, 3 ∣ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a065657.main := by
  intro h1 h2 r hr
  exact ⟨h1 r hr, h2 r hr⟩

end OMA.R_oeis_a065657_R1

