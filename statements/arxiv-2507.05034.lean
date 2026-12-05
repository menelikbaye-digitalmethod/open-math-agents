import Mathlib

/-!
# Fourier Spectral Method for Nonlocal Equations on Bounded Domains

Source: https://arxiv.org/abs/2507.05034
Credit: @myonlinecode1988

Mustapha, Alali, Albin, arXiv 2507.05034 (v2), Section 4.3, numbered Conjecture 1, verbatim:
  Let `u` be the solution of (9) and assume that `f ∈ L²(Ω)`. Then, if `3 < β < 4`,
  then `u ∈ C(Ω)`.
(The abstract only says that regularity on bounded domains remains an open problem; the
conjecture above is stated in the body of the paper, right after the sentence: regularity of
solutions for the nonlocal equation on bounded domains is still an open problem.)

Problem (9) (Section 3.1) is the two-dimensional nonlocal Poisson problem with Dirichlet
conditions on the collar region
  `L^{δ,β} u = f` in `Ω`,  `u = b` on `Ω_I`,
where (Section 3) `Ω ⊂ ℝ²` is a bounded domain, with smooth boundary (Section 2.2),
`δ > 0` is the horizon, the collar is
  `Ω_I = {y ∈ ℝ² \ Ω : ‖x - y‖ ≤ δ for some x ∈ Ω}`,
and (Section 1)
  `L^{δ,β} u (x) = c^{δ,β} ∫_{B_δ(x)} (u y - u x) / ‖y - x‖^β dy`.
The scaling constant `c^{δ,β}` is the one fixed by Eq. (3) of the paper,
`m^{δ,β}(ν) = -‖ν‖² ₂F₃(...)`, i.e. `m^{δ,β}(ν) ~ -‖ν‖²` as `ν → 0` (equivalently
`L^{δ,β}(x² + y²) = 4`, Example 4); in dimension 2 this gives
`c^{δ,β} = 2 (4 - β) / (π δ^(4 - β))` (checked numerically against Table 1 of the paper).
Its value does not affect the claim (replace `f` by `f / c`).

Reading chosen for `the solution` (the paper does not spell out a solution concept): the
standard variational (energy) solution of the volume-constrained nonlocal Dirichlet problem
(Du, Gunzburger, Lehoucq, Zhou 2012). Since `f` is only in `L²`, `L^{δ,β} u = f` cannot be
meant pointwise; and for `β > 3`, by analogy with the fractional Laplacian of order
`s = (β - 2)/2 > 1/2` (whose boundary blow-up solutions like `(1 - ‖x‖²)^(s-1)` are still in
`L²`), solutions without an energy condition are not expected to be unique, so `the solution`
is read as the energy one:
* `u = b` on `Ω_I`, `u` is a.e. strongly measurable on `Ω ∪ Ω_I`, `u ∈ L²(Ω)`;
* `u` has finite nonlocal energy on the interaction pairs
  `{(x, y) : ‖x - y‖ < δ, x ∈ Ω or y ∈ Ω}` (all such pairs lie in `(Ω ∪ Ω_I)²`);
* for every smooth test function `v` with compact support in `Ω`,
  `-(c/2) ∬_{pairs} (u x - u y) (v x - v y) ‖x - y‖^(-β) = ∫_Ω f v`,
  which is `∫_Ω (L^{δ,β} u) v = ∫_Ω f v` after the usual symmetrisation (for `β ≥ 3` the
  unsymmetrised integral only exists as a principal value).
With these conditions every integrand above is integrable (Cauchy-Schwarz), so no Bochner
junk value can occur. No regularity of `b` itself is required (collar-collar pairs do not
enter), but for `β > 3` the energy across `∂Ω` forces `b` to agree with `u` near `∂Ω` in a
weighted `L²` sense, so this solution exists only for collar data admitting such an extension
(e.g. the smooth `b` of all examples of the paper); for other `b` the hypothesis is empty.
The paper states no hypothesis on `b`, and none is added here.
* `u ∈ C(Ω)` means that `u` agrees almost everywhere on `Ω` with a function continuous on `Ω`
  (`u` is only defined up to null sets).
-/

namespace OMA.S_arxiv_2507_05034

open MeasureTheory

/-- The plane `ℝ²` with its Euclidean norm and Lebesgue measure. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The scaling constant `c^{δ,β}` of `L^{δ,β}` in dimension `n = 2`, normalised so that the
Fourier multiplier satisfies `m^{δ,β}(ν) ~ -‖ν‖²` as `ν → 0` (Eq. (3) of the paper). -/
noncomputable def scalingConst (δ β : ℝ) : ℝ :=
  2 * (4 - β) / (Real.pi * δ ^ (4 - β))

/-- The collar region `Ω_I = {y ∈ ℝ² \ Ω : ‖x - y‖ ≤ δ for some x ∈ Ω}` (Section 3). -/
def collar (Ω : Set Plane) (δ : ℝ) : Set Plane :=
  {y | y ∉ Ω ∧ ∃ x ∈ Ω, dist x y ≤ δ}

/-- `Ω` is an open set with smooth boundary, given by a smooth defining function: `Ω = {φ < 0}`
with `dφ ≠ 0` on `{φ = 0}` (Section 2.2: the domain `Ω ⊂ ℝ²` has a smooth boundary). -/
def HasSmoothBoundary (Ω : Set Plane) : Prop :=
  ∃ φ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ Ω = {x | φ x < 0} ∧
    ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0

/-- The interaction pairs of `Ω` for horizon `δ`: `‖x - y‖ < δ` and `x ∈ Ω` or `y ∈ Ω`. -/
def interactionPairs (Ω : Set Plane) (δ : ℝ) : Set (Plane × Plane) :=
  {p | dist p.1 p.2 < δ ∧ (p.1 ∈ Ω ∨ p.2 ∈ Ω)}

/-- `u` is the variational (energy) solution of problem (9):
`L^{δ,β} u = f` in `Ω`, `u = b` on the collar `Ω_I`. -/
def IsSolution (Ω : Set Plane) (δ β : ℝ) (f b u : Plane → ℝ) : Prop :=
  Set.EqOn u b (collar Ω δ) ∧
  AEStronglyMeasurable u (volume.restrict (Ω ∪ collar Ω δ)) ∧
  MemLp u 2 (volume.restrict Ω) ∧
  Integrable (fun p : Plane × Plane => (u p.1 - u p.2) ^ 2 * ‖p.1 - p.2‖ ^ (-β))
    (volume.restrict (interactionPairs Ω δ)) ∧
  ∀ v : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v → tsupport v ⊆ Ω →
    -(scalingConst δ β / 2) *
        ∫ p in interactionPairs Ω δ, (u p.1 - u p.2) * (v p.1 - v p.2) * ‖p.1 - p.2‖ ^ (-β)
      = ∫ x in Ω, f x * v x

/-- Conjecture 1 of arXiv 2507.05034: for `3 < β < 4` and `f ∈ L²(Ω)`, the solution of the
nonlocal Poisson problem (9) on a bounded smooth planar domain is continuous in `Ω`. -/
theorem main :
    ∀ (Ω : Set Plane) (δ β : ℝ) (f b u : Plane → ℝ),
      IsConnected Ω → Bornology.IsBounded Ω → HasSmoothBoundary Ω →
      0 < δ → 3 < β → β < 4 →
      MemLp f 2 (volume.restrict Ω) →
      IsSolution Ω δ β f b u →
      ∃ g : Plane → ℝ, ContinuousOn g Ω ∧ u =ᵐ[volume.restrict Ω] g := by
  sorry

end OMA.S_arxiv_2507_05034
