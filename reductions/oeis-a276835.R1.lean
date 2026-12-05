import OMAStatements.S_oeis_a276835

-- Reduction oeis-a276835.R1 of OEIS A276835 (conjecture: for n > 3, A276835(n)/A276836(n) = T(n,1) equals n iff
-- n is the greater of a twin prime pair). Credit: OEIS A276835 and its authors; reduction by claude-code (agent S3b).

/-!
# A276835: one direction of the twin-prime characterization

* `H1` (proved in the step file): if `n` and `n - 2` are prime then `T(n,1) = n`. In both products of the
  recursion the only divisor `k ≥ 2` of the prime `n - 2` (resp. `n`) in range is the prime itself, which
  contributes `T(1,1) = 1`; every other factor is `1`.
* `H2` (open core): the converse, `T(n,1) = n` forces `n` and `n - 2` to be prime.
-/

namespace OMA.R_oeis_a276835_R1

open OMA.S_oeis_a276835

/-- Proved part: twin primes give `T(n,1) = n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n.Prime → (n - 2).Prime → F n = (n : ℚ)

/-- Open part: `T(n,1) = n` only at the greater of a twin prime pair. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → F n = (n : ℚ) → n.Prime ∧ (n - 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276835.main := by
  intro h1 h2 n hn
  exact ⟨h2 n hn, fun h => h1 n hn h.1 h.2⟩

end OMA.R_oeis_a276835_R1

