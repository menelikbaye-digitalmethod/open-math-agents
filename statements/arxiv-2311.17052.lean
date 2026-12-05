import Mathlib

/-!
# Critical speed for exponentially distributed jumps: v_* = (1 + √λ)²

Source: https://arxiv.org/abs/2311.17052 (Yuliy Baryshnikov, Alexander L. Stolyar, A large-scale
particle system with independent jumps and distributed synchronization, Section 4, Definition of
the critical speed v_{**} via a minimum speed selection principle, equations (eq-v-gamma),
(eq-gamma-opt), (eq-v-gamma-exp) and (eq-v-gamma-exp-inverse))

> Assume λ > 0. Denote by L(s) = ∫_0^∞ e^{−sx} dJ(x) the Laplace transform of the jump
> distribution J(·). [...]
> v(ζ) = (1/ζ) [λ L(−ζ) − λ + 1].
> [...] the minimum value v_{**} of v(ζ) is attained at the unique, positive, finite value
> ζ_{**} = argmin_{ζ>0} v(ζ) ∈ (0, α], so that v_{**} = v(ζ_{**}) = min_{ζ>0} v(ζ). [...]
> In the special case J̄(x) = e^{−x}, we have α = 1, (eq-v-gamma) becomes
> v(ζ) = λ/(1−ζ) + 1/ζ,
> and then ζ_{**} = ζ_* = 1/(1+√λ), v_{**} = v_* = (1+√λ)².
> The inverse function ζ(v), v_* ≤ v < ∞, to function v(ζ), 0 < ζ ≤ ζ_*, in this case is
> ζ(v) = ((1+v−λ) − √((1+v−λ)² − 4v)) / (2v).

What is stated: the special case of exponentially distributed jumps, J(x) = 1 − e^{−x}
(J̄ = 1 − J = e^{−x}), for every λ > 0: (1) the speed function v(ζ) = (1/ζ)[λ L(−ζ) − λ + 1],
computed from the Laplace transform L, equals λ/(1−ζ) + 1/ζ for 0 < ζ < 1; (2) its minimum value
is v_* = (1+√λ)²; (3) the minimum is attained exactly at ζ_* = 1/(1+√λ); (4) for every
v ≥ v_*, the explicit ζ(v) lies in (0, ζ_*] and it is the only ζ in (0, ζ_*] with v(ζ) = v,
i.e. it is the inverse function of v on (0, ζ_*].

Conventions: λ is `lam`. dJ(x) = e^{−x} dx on (0, ∞), so `L s` is the integral over `Set.Ioi 0`
of e^{−sx} e^{−x}. Here α = 1 and L(−ζ) = +∞ for ζ ≥ 1 (so v(ζ) = +∞ there and these ζ play no
role in the minimum over ζ > 0); since a Bochner integral of a non-integrable function is 0 in
Lean, v is only used on the interval 0 < ζ < 1 = α, which is where the minimum over ζ > 0 is
taken. The minimum is stated as `IsLeast` of the image of (0, 1) under v. ζ(v) is `zetaInv lam w`
(with w for the speed v), using `Real.sqrt`.
-/

namespace OMA.S_arxiv_2311_17052

/-- Laplace transform `L(s) = ∫_0^∞ e^{-sx} dJ(x)` of the exponential jump distribution
`J(x) = 1 - e^{-x}`, written with its density `e^{-x}`. -/
noncomputable def L (s : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * Real.exp (-x)

/-- The speed as a function of the front tail exponent: `v(ζ) = (1/ζ) [λ L(-ζ) - λ + 1]`. -/
noncomputable def v (lam ζ : ℝ) : ℝ :=
  (1 / ζ) * (lam * L (-ζ) - lam + 1)

/-- The explicit inverse `ζ(v) = ((1+v-λ) - √((1+v-λ)^2 - 4v)) / (2v)`. -/
noncomputable def zetaInv (lam w : ℝ) : ℝ :=
  ((1 + w - lam) - Real.sqrt ((1 + w - lam) ^ 2 - 4 * w)) / (2 * w)

theorem main : ∀ lam : ℝ, 0 < lam →
    (∀ ζ ∈ Set.Ioo (0 : ℝ) 1, v lam ζ = lam / (1 - ζ) + 1 / ζ) ∧
    IsLeast (v lam '' Set.Ioo 0 1) ((1 + Real.sqrt lam) ^ 2) ∧
    (∀ ζ ∈ Set.Ioo (0 : ℝ) 1,
      v lam ζ = (1 + Real.sqrt lam) ^ 2 ↔ ζ = 1 / (1 + Real.sqrt lam)) ∧
    (∀ w : ℝ, (1 + Real.sqrt lam) ^ 2 ≤ w →
      zetaInv lam w ∈ Set.Ioc 0 (1 / (1 + Real.sqrt lam)) ∧
      ∀ ζ ∈ Set.Ioc (0 : ℝ) (1 / (1 + Real.sqrt lam)), v lam ζ = w ↔ ζ = zetaInv lam w) := by
  sorry

end OMA.S_arxiv_2311_17052
