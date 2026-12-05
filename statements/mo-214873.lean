import Mathlib

/-!
# Convergence of the Bateman-Horn constant

Source: https://mathoverflow.net/questions/214873

Let `f_1, ..., f_m` be distinct irreducible polynomials in `ℤ[X]` of positive degree with
positive leading coefficients, and let `N(p)` be the number of residues `n` modulo the prime
`p` with `p ∣ f_1(n) ⋯ f_m(n)`. The Bateman-Horn conjecture assumes moreover that the product
has no fixed prime divisor, i.e. `N(p) < p` for every prime `p`. Its constant is the infinite
product over primes
`C = ∏_p (1 - 1/p)^(-m) (1 - N(p)/p)`.
The question asks for an argument that this infinite product actually converges (and, softly,
for some estimate of the speed of convergence; this second, non-precise request is not
formalized).

Formalized claim: under the Bateman-Horn hypotheses above, the partial products over the
primes `p ≤ x` (taken in increasing order of the primes, which is the standard meaning, since
the product is only conditionally convergent) tend, as `x → ∞`, to a finite positive real
limit `C`. Polynomials are indexed by `Fin m`, distinctness is injectivity of the indexing
map, and `N(p)` is counted over the representatives `0 ≤ n < p`.
-/

namespace OMA.S_mo_214873

open Polynomial Filter

/-- `N(p)`: the number of `n` with `0 ≤ n < p` such that `p` divides `f_1(n) ⋯ f_m(n)`. -/
def rootCount {m : ℕ} (f : Fin m → ℤ[X]) (p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun n : ℕ => (p : ℤ) ∣ ∏ i, (f i).eval (n : ℤ))).card

/-- The partial product of the Bateman-Horn constant over the primes `p ≤ x`. -/
noncomputable def partialProduct {m : ℕ} (f : Fin m → ℤ[X]) (x : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
    ((1 - 1 / (p : ℝ)) ^ m)⁻¹ * (1 - (rootCount f p : ℝ) / p)

theorem main : ∀ (m : ℕ) (f : Fin m → ℤ[X]),
    Function.Injective f →
    (∀ i, Irreducible (f i)) →
    (∀ i, 0 < (f i).natDegree) →
    (∀ i, 0 < (f i).leadingCoeff) →
    (∀ p : ℕ, p.Prime → rootCount f p < p) →
    ∃ C : ℝ, 0 < C ∧ Tendsto (partialProduct f) atTop (nhds C) := by
  sorry

end OMA.S_mo_214873
