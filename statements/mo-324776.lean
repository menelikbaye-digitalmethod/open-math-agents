import Mathlib

/-!
# Measures on formal power series over a finite field

Source: https://mathoverflow.net/questions/324776
Credit: @pankajarm

What is stated: the second question (is the proposed set function a measure?) is answered in the
negative. For a prime p and a subset X of the power series ring F_p[[t]], the asker lets pi_d
keep the first d terms of a series and puts mu(X) = lim_{d -> infinity} |pi_d(X)| / p^d.
`HasMu p X m` says that this limit exists and equals m. `main` says: every one-point set has
mu = 0, yet there is a countable set S with mu(S) = 1. So mu is not countably additive on any
sigma-algebra that contains the one-point sets (S is the disjoint countable union of its points,
and the sum of their mu-values is 0, not 1).
Reading choices: F_p[[t]] is `PowerSeries (ZMod p)`; pi_d is `PowerSeries.trunc d` (the polynomial
formed by the coefficients of t^0, ..., t^(d-1)); |pi_d(X)| is `Set.ncard` of the image (the image
lies in the finite set of polynomials of degree less than d); the limit is taken in the reals.
Asks left out: the first question (references for measures on F_p[[t]], i.e. Haar measure) and
the request for a different, usable measure.
How it is settled: proved in the proof file; S is the set of polynomials, which is countable and
whose truncations give all p^d polynomials of degree less than d.
-/

namespace OMA.S_mo_324776

open Filter Topology

/-- The asker's candidate: `mu(X) = lim_{d -> infinity} |pi_d(X)| / p^d` exists and equals `m`. -/
def HasMu (p : ℕ) (X : Set (PowerSeries (ZMod p))) (m : ℝ) : Prop :=
  Tendsto (fun d : ℕ => (((PowerSeries.trunc d) '' X).ncard : ℝ) / (p : ℝ) ^ d) atTop (𝓝 m)

theorem main : ∀ p : ℕ, p.Prime →
    (∀ x : PowerSeries (ZMod p), HasMu p {x} 0) ∧
    ∃ S : Set (PowerSeries (ZMod p)), S.Countable ∧ HasMu p S 1 := by sorry

end OMA.S_mo_324776
