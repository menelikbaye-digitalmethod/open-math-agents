import Mathlib

/-!
# Integer moments of mixed derivatives of ζ at its nontrivial zeros

Source: Christopher Hughes and Andrew Pearce-Crump, *Integer moments of the derivatives of the
Riemann zeta function*, https://arxiv.org/abs/2509.07792 (2025), Conjecture 3 (which contains
Conjecture 4).

**Conjecture 3.** Assume the Riemann Hypothesis. For `n₁, …, n_k ∈ ℕ`, the moments of mixed
derivatives of `ζ(s)`, evaluated at the non-trivial zeros `ρ = 1/2 + iγ` of `ζ(s)`, satisfy

`∑_{0<γ≤T} ζ^{(n₁)}(1/2 + iγ) ⋯ ζ^{(n_k)}(1/2 + iγ)`
`  ∼ (-1)^{n₁+⋯+n_k+k} · n₁! ⋯ n_k! / (n₁+⋯+n_k+1)! · (T/2π) (log(T/2π))^{n₁+⋯+n_k+1}`

as `T → ∞`.

**Conjecture 4** is the case `n₁ = ⋯ = n_k = n` (`k` a non-negative integer, `n ∈ ℕ`), with
constant `(-1)^{k(n+1)} (n!)^k / (kn+1)!`; `main` contains it.

## Formalization notes

* The Riemann Hypothesis is a hypothesis of `main` (Mathlib's `RiemannHypothesis`), as in the
  paper. Under it, every zero `ρ` of `ζ` with `Im ρ > 0` is nontrivial and has `Re ρ = 1/2`, so
  summing over the ordinates `γ ∈ (0, T]` with `ζ(1/2 + iγ) = 0` is the paper's sum over the
  nontrivial zeros `ρ = 1/2 + iγ` with `0 < γ ≤ T`.
* Zeros are counted with multiplicity: the term of the zero `1/2 + iγ` is weighted by
  `analyticOrderNatAt riemannZeta (1/2 + iγ)`. This is the convention of the paper's
  derivation: Section 7 writes the sum as the contour integral of `ζ'/ζ(s) ∏_j ζ(s + α_j)`,
  whose residue at a zero `ρ` is the multiplicity of `ρ` times `∏_j ζ(ρ + α_j)`. Mathlib's
  `riemannZeta` is analytic on `ℂ \ {1}` (`analyticOn_riemannZeta`) and not identically zero
  there, so this order is the true multiplicity (finite, and positive at a zero), not a junk
  value.
* The index set `{γ | 0 < γ ≤ T, ζ(1/2 + iγ) = 0}` is finite, since `ζ` has finitely many zeros
  in a compact set (`IsCompact.inter_riemannZetaZeros_finite`). So the `finsum` is the genuine
  finite sum, not the junk value `0` of an infinite support.
* `ζ^{(n)}` is `iteratedDeriv n riemannZeta`. Every point `1/2 + iγ` is at distance at least
  `1/2` from the pole `s = 1`, and `riemannZeta` is analytic on a neighbourhood of it, so these
  are the true derivatives; the junk value `riemannZeta 1` plays no role.
* `ℕ` in Conjectures 3 and 4 means the positive integers: Section 8 sums over
  `n₁ ≥ 1, …, n_k ≥ 1`, and for `n_j = 0` the left side vanishes identically (`ζ(ρ) = 0`) while
  the right side does not. So `main` requires `1 ≤ n j` for every `j`.
* `k` ranges over all of `ℕ`. For `k = 0` (empty product) the statement is the Riemann–von
  Mangoldt asymptotic `N(T) ∼ (T/2π) log(T/2π)`. It is kept because Conjecture 4 is stated for
  every non-negative integer `k`.
* `∼` is `Asymptotics.IsEquivalent atTop` (`(u - v) = o(v)`). The constant is nonzero, so this
  is the same as the ratio of the two sides tending to `1`.

## Why Conjecture 1 is not the formal target

Section 8 derives Conjecture 3 from Conjecture 1, the full expansion (1.1) of the shifted moment
`∑_{0<γ≤T} ∏_j ζ(1/2 + iγ + α_j)`, by differentiating at least once in every shift `α_j` at
`α = 0`. Conjecture 1 cannot be formalized faithfully as an open problem, because (1.1) as
printed is false. Its term `(T/2π) log(T/2π)` comes, in Section 7, from
`(1/2π) ∫_1^T log(t/2π) ∏_j ζ(1/2 + it + α_j) dt`, whose main part is
`(1/2π) ∫_1^T log(t/2π) dt = (T/2π) log(T/2π) - T/2π + O(1)`. With the printed term, (1.1)
fails for `k = 1` at the admissible shift `α₁ = 0`. There the left side is `∑ ζ(ρ) = 0`. On the
right, by (9.2) and the Laurent expansions of Section 9.1, the holomorphic extension of the main
term (Remark (5)) at `α₁ = 0` is `(1/2π) ∫_1^T (-log(t/2π)) dt + (T/2π) log(T/2π)`, which is
`T/2π + O(1)` and not `O(T^{1/2+ε})`. The discrepancy does not depend on the shifts, so it
drops out of every derivative used in Sections 8 and 9, and Conjecture 3 is unaffected.
-/

namespace OMA.S_arxiv_2509_07792

open Complex Filter Asymptotics

/-- The ordinates `γ ∈ (0, T]` of the zeros `1/2 + iγ` of `ζ` on the critical line. -/
noncomputable def zeroOrdinates (T : ℝ) : Set ℝ :=
  {γ | 0 < γ ∧ γ ≤ T ∧ riemannZeta (1 / 2 + γ * I) = 0}

/-- The multiplicity of `1/2 + iγ` as a zero of `ζ` (its order of vanishing). -/
noncomputable def zeroMultiplicity (γ : ℝ) : ℕ :=
  analyticOrderNatAt riemannZeta (1 / 2 + γ * I)

/-- The moment of mixed derivatives
`∑_{0<γ≤T} ζ^{(n_0)}(1/2 + iγ) ⋯ ζ^{(n_{k-1})}(1/2 + iγ)`, zeros counted with multiplicity. -/
noncomputable def mixedMoment {k : ℕ} (n : Fin k → ℕ) (T : ℝ) : ℂ :=
  ∑ᶠ γ ∈ zeroOrdinates T,
    (zeroMultiplicity γ : ℂ) * ∏ j, iteratedDeriv (n j) riemannZeta (1 / 2 + γ * I)

/-- The constant `(-1)^{N+k} n_0! ⋯ n_{k-1}! / (N+1)!`, where `N = n_0 + ⋯ + n_{k-1}`. -/
noncomputable def leadingConstant {k : ℕ} (n : Fin k → ℕ) : ℝ :=
  (-1) ^ (∑ j, n j + k) * (∏ j, ((n j).factorial : ℝ)) / ((∑ j, n j + 1).factorial : ℝ)

/-- The conjectured leading term `c · (T/2π) (log(T/2π))^{N+1}`, where `N = n_0 + ⋯ + n_{k-1}`
and `c = leadingConstant n`. -/
noncomputable def mainTerm {k : ℕ} (n : Fin k → ℕ) (T : ℝ) : ℂ :=
  ((leadingConstant n * (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) ^ (∑ j, n j + 1) :
    ℝ) : ℂ)

/-- Conjecture 3 of Hughes and Pearce-Crump (arXiv:2509.07792): under the Riemann Hypothesis,
for every `k` and all `n_0, …, n_{k-1} ≥ 1`, the multiplicity-weighted sum over the zeros
`1/2 + iγ`, `0 < γ ≤ T`, of `∏_j ζ^{(n_j)}(1/2 + iγ)` is asymptotic to
`(-1)^{N+k} ∏_j n_j! / (N+1)! · (T/2π) (log(T/2π))^{N+1}`, `N = ∑_j n_j`, as `T → ∞`. -/
theorem main : RiemannHypothesis →
    ∀ (k : ℕ) (n : Fin k → ℕ), (∀ j, 1 ≤ n j) → mixedMoment n ~[atTop] mainTerm n := by
  sorry

end OMA.S_arxiv_2509_07792
