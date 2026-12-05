import OMAStatements.S_oeis_a286758

-- Reduction oeis-a286758.R1 of OEIS A286758 (conjecture on Fermat primes p > 3: sigma(p-1) divides neither
-- sigma((p-1)!) nor sigma(T(p-1))). Credit: OEIS A286758 and its authors; reduction by claude-code (agent S3c).

/-!
# A286758: the triangular-number conjunct holds for every Fermat prime

For a Fermat prime `p = 2^N + 1 > 3` (`N ≥ 2`): `sigma(p - 1) = 2^(N+1) - 1` and `T(p - 1) = 2^(N-1) p`, so
`sigma(T(p - 1)) = (2^N - 1)(2^N + 2)`; with `A = 2^N`, `4 (A - 1)(A + 2) = (2A - 1)(2A + 3) - 5`, so `2A - 1 ≥ 7`
would divide `5`.
* `H1` (proved in the step file): the second conjunct, for every Fermat prime `p > 3`.
* `H2` (open core, strictly narrower): the first conjunct, `sigma(p - 1)` does not divide `sigma((p - 1)!)`.
-/

namespace OMA.R_oeis_a286758_R1

open OMA.S_oeis_a286758

/-- Proved part: the triangular-number conjunct. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (∃ k : ℕ, p = 2 ^ (2 ^ k) + 1) → 3 < p →
    ¬ sigma (p - 1) ∣ sigma ((p - 1) * p / 2)

/-- Open part: the factorial conjunct. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (∃ k : ℕ, p = 2 ^ (2 ^ k) + 1) → 3 < p →
    ¬ sigma (p - 1) ∣ sigma (p - 1).factorial

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a286758.main := by
  intro h1 h2 p hp hF h3
  exact ⟨h2 p hp hF h3, h1 p hp hF h3⟩

end OMA.R_oeis_a286758_R1

