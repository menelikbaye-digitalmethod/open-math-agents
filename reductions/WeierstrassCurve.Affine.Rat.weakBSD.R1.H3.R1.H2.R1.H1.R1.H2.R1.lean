import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2
-- Credit: @theopavlove

/-!
The step asks for entire, strip-bounded continuations of the completed additive twists
`(2π)^(-s) Γ(s) ∑ a_n e(n r) n^(-s)` of the elliptic coefficients `a_n = E.LFunction n`,
for every rational `0 ≤ r < 1`.  This file splits it into three independent statements, none
of which mentions the others.

* `H1` (arithmetic structure of the coefficients; elementary). `a₁ = 1`, coprime
  multiplicativity, and at every prime `p` a degree-two recurrence
  `a_{p^(k+2)} = a_p a_{p^(k+1)} - c a_{p^k}` with `c ∈ {p, 0}` (`c = p` at primes of good
  reduction, `c = 0` at bad primes).  All three follow from the Euler product definition of
  `WeierstrassCurve.LFunction`: `ArithmeticFunction.isMultiplicative_eulerProduct` and the
  local `ofPowerSeries` factors `1 - a T + p T²`, `1 ∓ T`, `1`.
* `H2` (multiplicative twists; analytic). For every Dirichlet character at every modulus, the
  completed multiplicative twist `(2π)^(-s) Γ(s) ∑ a_n χ(n) n^(-s)` has an entire continuation
  bounded on the strip `0 ≤ Re s ≤ 2`.
* `H3` (additive from multiplicative; combinatorial). Any coefficient sequence with the
  structure of `H1` whose completed multiplicative twists all continue as in `H2` also has
  all its completed additive twists continue.  Route: partition `n` by its part supported on
  the denominator of `r`, expand each unit stratum by Dirichlet character orthogonality into
  multiplicative twists, and eliminate the dilated strata by the prime recurrences; the local
  Euler factors introduced by restricting to coprime parts cancel the generating functions of
  the `p`-power strata exactly (their product is `1` minus a degree-two polynomial), so the
  combination is a finite sum of entire strip-bounded functions.

`main` instantiates the transfer at `a_n = E.LFunction n`, using the structure and the
multiplicative twists.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-- The arithmetic structure of the elliptic coefficients: normalized at `1`, multiplicative
on coprime parts, and degree-two at every prime. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.LFunction 1 = 1 ∧
    (∀ m n : ℕ, m.Coprime n → E.LFunction (m * n) = E.LFunction m * E.LFunction n) ∧
    ∀ p : ℕ, p.Prime → ∃ c : ℤ, (c = (p : ℤ) ∨ c = 0) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - c * E.LFunction (p ^ k)

/-- Entire, strip-bounded continuations of the completed multiplicative (Dirichlet character)
twists of the elliptic L-series, at every modulus. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
        (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖L s‖ ≤ M) ∧
        ∀ s : ℂ, 3 / 2 < s.re →
          L s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ) * (χ n : ℂ)) s

/-- The additive-from-multiplicative transfer for normalized multiplicative coefficient
sequences with degree-two local recurrences. -/
def H3 : Prop :=
  ∀ a : ℕ → ℤ, a 1 = 1 →
    (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) →
    (∀ p : ℕ, p.Prime → ∃ c : ℤ, (c = (p : ℤ) ∨ c = 0) ∧
      ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - c * a (p ^ k)) →
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
        (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖L s‖ ≤ M) ∧
        ∀ s : ℂ, 3 / 2 < s.re →
          L s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            LSeries (fun n : ℕ ↦ (a n : ℂ) * (χ n : ℂ)) s) →
    ∀ r : ℚ, 0 ≤ r → r < 1 → ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖L s‖ ≤ M) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        L s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
          LSeries (fun n : ℕ ↦ (a n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))) s

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 E hE r hr0 hr1
  refine h3 (fun n ↦ E.LFunction n) (@h1 E hE).1 ((@h1 E hE).2.1) ((@h1 E hE).2.2) ?_ r hr0 hr1
  intro q hq χ
  exact @h2 E hE q hq χ

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1
