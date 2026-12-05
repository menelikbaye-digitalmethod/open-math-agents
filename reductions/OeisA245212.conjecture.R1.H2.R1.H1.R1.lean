import OMAReductions.R_OeisA245212_conjecture_R1_H2_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib

-- Reduction OeisA245212.conjecture.R1.H2.R1.H1.R1 of step OeisA245212.conjecture.R1.H2.R1.H1
-- Credit: @PetrouilFan

/-!
# Two-adic moment-order refinement of the odd-part step

The step asks: for `1 ≤ k`, odd `m > 1` with `m.primeFactors.card` at most the
sum of two-adic valuations of `m.factorization p + 2`, and with no odd prime of
exponent one in `2^k*m`, the value `a (2^k*m)` differs from `σ 1 (2^k*m)`.

The refinement adds the two-adic moment-order identity of the weighted divisor
sum as an extra premise. This is a genuine separable open core: the upstream
proved lemma `odd_moment_order` (parent R1.lean:193) derives that identity from
`Odd m`, which is already a premise of the step, so the glue transfers any
counterexample of the step to one satisfying the refined premise. `H1` does not
restate the step (it carries an extra premise) and does not depend on an
answer; `H2` is the upstream-proved identity.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R1

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.sigma

/-- Open core: the step with the two-adic moment-order identity added as an
extra premise. -/
def H1 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → Odd m → 1 < m →
    m.primeFactors.card ≤ (∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p+2)) →
    (¬ ∃ p b : ℕ, p.Prime ∧ Odd p ∧ p.Coprime b ∧ 2^k*m = p*b) →
    padicValNat 2 (∑ d ∈ m.divisors, d*d.divisors.card) + m.primeFactors.card =
      padicValNat 2 m.divisors.card + ∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p+2) →
    OeisA245212.a (2^k*m) ≠ (σ 1 (2^k*m) : ℤ)

/-- Upstream-proved bridge: the two-adic order of the weighted divisor sum
(`odd_moment_order`, parent R1.lean:193). -/
def H2 : Prop := ∀ m : ℕ, Odd m →
    padicValNat 2 (∑ d ∈ m.divisors, d*d.divisors.card) + m.primeFactors.card =
      padicValNat 2 m.divisors.card + ∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p+2)

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H2_R1.H1 := by
  intro hOpen hBridge k m hk hm hm1 hcard hno
  exact hOpen k m hk hm hm1 hcard hno (hBridge m hm)

end OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R1
