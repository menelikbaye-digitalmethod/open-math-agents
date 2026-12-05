import Mathlib

/-!
# Backward self-similar solutions for compressible Navier-Stokes equations

Source: https://arxiv.org/abs/1911.00339
Authors: Pierre Germain, Tsukasa Iwabuchi, Tristan Leger
Published: Nonlinearity 34 (2021), no. 2, 868-893
Credit: @MatthewTomas

Conjecture 1.3 (Section 1.5) conjectures that there are no nontrivial radially symmetric
backward self-similar solutions of the full compressible Navier-Stokes-Fourier system (cNS)
in R^d (d >= 1) with ideal gas law (pi = rho R theta, R > 0), Joule's first law
(e = C_V theta, C_V > 0), Fourier's law (q = kappa grad theta, kappa > 0), and constant
Newtonian Lame coefficients (mu > 0, 2 mu + d lambda >= 0).

Under the radial backward self-similar ansatz (1.2), (cNS) reduces to the radial ODE system
(1.4) for scalar profiles P, U, Theta : (0, infinity) -> R with non-negative density P >= 0
and temperature Theta >= 0 (Section 1.4). Because Conjecture 1.3 is stated briefly without
repeating the function class, we formalize the canonical reading combining:
- Theorem 1.1 regularity and boundedness on (0, infinity):
  P in C^1((0, infinity)), U and Theta in C^2((0, infinity)), and P, U, U', Theta, Theta'
  bounded on (0, infinity) (covering both smooth and cavitating profiles at r = 0);
- the natural self-similar far-field asymptotics (1.3):
  P(r) -> P_inf, r * U(r) -> U_inf, and r^2 * Theta(r) -> Theta_inf as r -> infinity;
- strict effective radial viscosity 2 * mu + lambda > 0 (automatic for d >= 2 from mu > 0
  and 2 * mu + d * lambda >= 0, and also required in Theorem 1.1 for d = 1 so the viscous
  term does not vanish).

The conclusion matches Theorems 1.1 and 1.2: every such solution is trivial, i.e.,
U = 0, Theta = 0, and P is constant on (0, infinity).
-/

namespace OMA.S_arxiv_1911_00339

open Filter Set
open scoped Topology

noncomputable section

/-- Boundedness of a scalar profile on `(0, ∞)`. -/
def BoundedOnPos (f : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ r > 0, |f r| ≤ M

/-- Physical parameters of the compressible Navier-Stokes-Fourier system (cNS) in Section 1.1
of arXiv:1911.00339: dimension `d ≥ 1`, heat capacity `C_V > 0`, ideal gas constant `R > 0`,
thermal conductivity `κ > 0`, and Lamé coefficients `μ > 0`, `2μ + dλ ≥ 0`, with
`2μ + λ > 0` (automatic for `d ≥ 2`, and needed at `d = 1` so viscosity does not vanish). -/
structure Params where
  d : ℕ
  C_V : ℝ
  R : ℝ
  κ : ℝ
  μ : ℝ
  lam : ℝ
  hd : 1 ≤ d
  hC_V : 0 < C_V
  hR : 0 < R
  hκ : 0 < κ
  hμ : 0 < μ
  hlame : 0 ≤ 2 * μ + (d : ℝ) * lam
  hvisc : 0 < 2 * μ + lam

/-- The radial backward self-similar ODE system (1.4) of arXiv:1911.00339 on `(0, ∞)`
for density profile `P`, radial velocity profile `U`, and temperature profile `Θ`. -/
def SolvesBackwardSelfSimilarODE (p : Params) (P U Θ : ℝ → ℝ) : Prop :=
  ∀ r > 0,
    let d1 : ℝ := (p.d : ℝ) - 1
    let E : ℝ → ℝ := fun s => U s ^ 2 / 2 + p.C_V * Θ s
    let radialLapU : ℝ := deriv (deriv U) r + d1 / r * deriv U r - d1 / r ^ 2 * U r
    -- Continuity equation (first equation of (1.4))
    (1 / 2 : ℝ) * r * deriv P r + deriv P r * U r +
      P r * (deriv U r + d1 / r * U r) = 0 ∧
    -- Momentum equation (second equation of (1.4))
    (1 / 2 : ℝ) * P r * U r +
      (1 / 2 : ℝ) * r * deriv (fun s => P s * U s) r +
      deriv (fun s => P s * U s ^ 2) r +
      d1 / r * P r * U r ^ 2 +
      deriv (fun s => P s * p.R * Θ s) r =
      (2 * p.μ + p.lam) * radialLapU ∧
    -- Energy equation (third equation of (1.4))
    P r * E r +
      (1 / 2 : ℝ) * r * deriv (fun s => P s * E s) r +
      deriv (fun s => U s * P s * E s + U s * P s * p.R * Θ s) r +
      d1 / r * (U r * P r * E r + U r * P r * p.R * Θ r) -
      p.κ * (deriv (deriv Θ) r + d1 / r * deriv Θ r) =
      2 * p.μ * (deriv U r ^ 2 + d1 / r ^ 2 * U r ^ 2) +
        p.lam * (deriv U r + d1 / r * U r) ^ 2 +
        (2 * p.μ + p.lam) * radialLapU * U r

/-- Theorem 1.1 regularity, non-negativity, and boundedness on `(0, ∞)` for profiles
`(P, U, Θ)`. -/
def AdmissibleProfile (P U Θ : ℝ → ℝ) : Prop :=
  (∀ r > 0, 0 ≤ P r ∧ 0 ≤ Θ r) ∧
  ContDiffOn ℝ 1 P (Ioi 0) ∧
  ContDiffOn ℝ 2 U (Ioi 0) ∧
  ContDiffOn ℝ 2 Θ (Ioi 0) ∧
  BoundedOnPos P ∧
  BoundedOnPos U ∧
  BoundedOnPos (deriv U) ∧
  BoundedOnPos Θ ∧
  BoundedOnPos (deriv Θ)

/-- Natural self-similar far-field asymptotics (1.3) of arXiv:1911.00339 as `r → ∞`:
`P(r) → P_∞`, `U(r) ~ U_∞ / r`, and `Θ(r) ~ Θ_∞ / r^2`. -/
def HasSelfSimilarDecay (P U Θ : ℝ → ℝ) : Prop :=
  ∃ P_inf U_inf Θ_inf : ℝ,
    Tendsto P atTop (𝓝 P_inf) ∧
    Tendsto (fun r => r * U r) atTop (𝓝 U_inf) ∧
    Tendsto (fun r => r ^ 2 * Θ r) atTop (𝓝 Θ_inf)

/-- Conjecture 1.3 of Germain, Iwabuchi, and Leger (arXiv:1911.00339):
every radially symmetric backward self-similar solution `(P, U, Θ)` of (cNS) in the
admissible bounded class with far-field decay (1.3) is trivial (`U ≡ 0`, `Θ ≡ 0`, and `P`
constant on `(0, ∞)`). -/
theorem main :
    ∀ (p : Params) (P U Θ : ℝ → ℝ),
      AdmissibleProfile P U Θ →
      HasSelfSimilarDecay P U Θ →
      SolvesBackwardSelfSimilarODE p P U Θ →
      (∀ r > 0, U r = 0 ∧ Θ r = 0) ∧ ∃ c : ℝ, ∀ r > 0, P r = c := by
  sorry

end

end OMA.S_arxiv_1911_00339
