import OMAReductions.R_oeis_a338790_R1

-- Reduction oeis-a338790.R1.H1.R1 of step oeis-a338790.R1.H1
-- Credit: @PetrouilFan

/-!
# Structure-refinement of the `n ≡ 2 (mod 4)` step

The step asks: for `0 < n` with `n % 4 = 2`, a squared prime factor and
`rad n ^ 2 = sigma 1 n`, we get `n = 1782`.

`H1` is the separable open core: the step with the upstream-proved factorization
structure of any solution added as an extra premise. `H2` is that structure
theorem (`structure_thm`, parent R1.lean:79): from `1 < n` and the verbatim step
hypothesis `rad n ^ 2 = sigma 1 n` it yields `2 ∣ n`, a prime of exponent one and
a prime of exponent at least two. Since `n % 4 = 2` gives `1 < n`, the glue
transfers any step counterexample into `H1`. `H1` is strictly weaker than the
step (it carries an extra premise), and neither hypothesis mentions the target
or the other.
-/

namespace OMA.R_oeis_a338790_R1_H1_R1

open OMA.S_oeis_a338790 (rad)
open ArithmeticFunction

/-- Open core: the step with the factorization structure of a solution added. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n % 4 = 2 → (∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ n) →
    rad n ^ 2 = ArithmeticFunction.sigma 1 n →
    (2 ∣ n ∧ (∃ p ∈ n.primeFactors, n.factorization p = 1) ∧
      (∃ q ∈ n.primeFactors, 2 ≤ n.factorization q)) →
    n = 1782

/-- Upstream-proved bridge: the factorization structure of any solution `n > 1`
(`structure_thm`, parent R1.lean:79). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → rad n ^ 2 = ArithmeticFunction.sigma 1 n →
    2 ∣ n ∧ (∃ p ∈ n.primeFactors, n.factorization p = 1) ∧
      (∃ q ∈ n.primeFactors, 2 ≤ n.factorization q)

theorem main : H1 → H2 → OMA.R_oeis_a338790_R1.H1 := by
  intro hOpen hStruct n hn h4 hsq hrad
  exact hOpen n hn h4 hsq hrad (hStruct n (by omega) hrad)

end OMA.R_oeis_a338790_R1_H1_R1
