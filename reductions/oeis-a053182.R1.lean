import OMAStatements.S_oeis_a053182

-- Reduction oeis-a053182.R1 of A053182: Primes p such that p^2 + p + 1 is prime.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The Bateman-Horn prediction for A053182, split into its three ingredients

`OMA.S_oeis_a053182.main` asserts that the Euler product of the local factors converges to a
positive `C` and that the count of primes `p ≤ x` with `p^2 + p + 1` prime is asymptotic to
`C/2 * ∫_2^x dt / log(t)^2`.

The proof needs three genuinely different inputs:

* `H1`: the Euler product converges to a positive limit. This is the local (arithmetic) part:
  the factor at `q` is `(1 - ω(q)/q) / (1 - 1/q)^2`, `ω(q) = 2 + (-3|q)` for `q ≠ 3`, so the
  product is `∏ (1 - (-3|q)/q + O(1/q^2))`; its convergence is the convergence of
  `∑_p (-3|p)/p`, i.e. `L(1, (-3|·)) ≠ 0`.
* `H2`: the global count asymptotic in the `x / log(x)^2` form, given the value of the constant.
  This is the open Bateman-Horn part for the pair `(X, X^2 + X + 1)`; it is the instance of
  `BatemanHornConjecture.bateman_horn_conjecture` for these two polynomials.
* `H3`: the elementary integral asymptotic `∫_2^x dt / log(t)^2 ~ x / log(x)^2`. This is pure
  calculus (integrate by parts against `Li`); it is not in this Mathlib version.

`main` combines them.
-/

namespace OMA.R_oeis_a053182_R1

open Filter Asymptotics
open scoped Topology
open OMA.S_oeis_a053182

/-- The Euler product defining the Bateman-Horn constant of the pair `(X, X^2 + X + 1)`
converges to a positive limit. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ Tendsto partialProduct atTop (𝓝 C)

/-- The Bateman-Horn asymptotic for the pair `(X, X^2 + X + 1)` in the `x / log(x)^2` form,
given the value `C` of the Euler product. -/
def H2 : Prop :=
  ∀ C : ℝ, 0 < C → Tendsto partialProduct atTop (𝓝 C) →
    (fun x : ℝ => (count x : ℝ)) ~[atTop]
      (fun x : ℝ => C / 2 * (x / (Real.log x) ^ 2))

/-- The elementary integral asymptotic `∫_2^x dt / log(t)^2 ~ x / log(x)^2`. -/
def H3 : Prop :=
  (fun x : ℝ => ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2) ~[atTop]
    (fun x : ℝ => x / (Real.log x) ^ 2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a053182.main := by
  intro h1 h2 h3
  obtain ⟨C, hC, hT⟩ := h1
  refine ⟨C, hC, hT, ?_⟩
  have hconst : (fun _ : ℝ => C / 2) ~[atTop] (fun _ : ℝ => C / 2) := IsEquivalent.refl
  have hmul := hconst.mul h3
  exact (h2 C hC hT).trans hmul.symm

end OMA.R_oeis_a053182_R1
