import Mathlib

namespace OMA.S_mo_206938

open Filter MeasureTheory Set
open scoped BigOperators Topology

def contentProduct (z : ℂ) (μ : YoungDiagram) : ℂ :=
  ∏ c ∈ μ.cells, (z + (c.2 : ℂ) - (c.1 : ℂ))

def hookProduct (μ : YoungDiagram) : ℕ :=
  ∏ c ∈ μ.cells, (μ.rowLen c.1 - c.2 + (μ.colLen c.2 - c.1) - 1)

noncomputable def diagramMass (z z' : ℂ) (ξ : ℝ) (μ : YoungDiagram) : ℂ :=
  Complex.cpow (1 - (ξ : ℂ)) (z * z') *
    contentProduct z μ * contentProduct z' μ * (ξ : ℂ) ^ μ.cells.card /
    (hookProduct μ : ℂ) ^ 2

def PositiveParameters (z z' : ℂ) : Prop :=
  ∀ μ : YoungDiagram, (contentProduct z μ * contentProduct z' μ).im = 0 ∧
    0 ≤ (contentProduct z μ * contentProduct z' μ).re

noncomputable def profile (μ : YoungDiagram) (x : ℝ) : ℝ :=
  let s := (Real.sqrt (max 1 (μ.cells.card : ℝ)))⁻¹
  sSup ({|x|} ∪
    (fun c : ℕ × ℕ => s * ((c.1 : ℝ) + (c.2 : ℝ) + 2) -
      |x - s * ((c.2 : ℝ) - (c.1 : ℝ))|) '' (↑μ.cells : Set (ℕ × ℕ)))

noncomputable def deviationMass
    (z z' : ℂ) (ξ : ℝ) (ω : ℝ → ℝ) (ε : ℝ) : ℝ := by
  classical
  exact ∑' μ : YoungDiagram,
    if ∃ x : ℝ, ε < |profile μ x - ω x| then (diagramMass z z' ξ μ).re else 0

def IsLimitShape (z z' : ℂ) (ω : ℝ → ℝ) : Prop :=
  LipschitzWith 1 ω ∧ (∀ x, |x| ≤ ω x) ∧
    Integrable (fun x => ω x - |x|) ∧ (∫ x, (ω x - |x|)) = 2 ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun ξ => deviationMass z z' ξ ω ε) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 0)

/--
# No limit shape for random Young diagrams under z-measure?

Source: https://mathoverflow.net/questions/206938
Asker: Austen.
Credit: @evnsnclr

For every fixed parameter pair for which the mixed z-measures are probability
measures, the random Young diagram has no deterministic Plancherel-style limit
shape as the mixing parameter tends to one from below.

The question asks about values where the z-measure is positive. We use
nonnegative masses, allowing zero mass on individual diagrams. Definition 1.4
of the cited paper (https://arxiv.org/abs/math-ph/0305043) allows all complex
parameter pairs. We test the product of the two content factors on every
diagram, as in Proposition 1.8 for nonzero parameters. If either parameter
is zero, the measure is concentrated on the empty diagram for every ξ in
(0, 1). Its profile encloses zero area, so it falls outside the stated
area-two limit shape convention.
The mass in Definition 1.4 uses the reciprocal hook product for the number of
standard tableaux divided by the size factorial. Rows and columns are
zero-based, with content equal to column minus row.

We read the comparison with the Plancherel limit form in the classical
area normalization. We divide both axes by the square root of the diagram
size and use uniform convergence in probability of the boundary in Russian
coordinates, with horizontal coordinate column minus row and vertical
coordinate column plus row. Each box contributes a cone from its upper
corner to the upper boundary, and the empty profile is the absolute value
function. The limit profile is a 1-Lipschitz majorant of the absolute
value function that encloses the same area as the normalized nonempty
diagrams. This area is two because the coordinate transform has absolute
determinant two. Austen’s answer uses the mixed regime with fixed
parameters and the negative binomial mixing parameter ξ in (0, 1)
approaching one.

Not stated here: the fixed-size counterpart discussed in the cited paper
and the explanation via the Frobenius coordinate processes. The theorem
states the central yes-or-no claim in the mixed regime used in the answer.

Controls: for all 30 diagrams of sizes zero through six, the hook formula
was checked against recursive standard tableau counts. The profiles were
checked against vertical slices of rotated boxes and for the stated area.
At ξ = 0.4, the mass sums by size were checked against negative binomial
masses for five pairs, covering integer, real noninteger, and conjugate
nonreal parameters.
For parameter pairs (0, 2), (2, 0), and (0, 0) at ξ = 0.4, 0.9, and 0.99,
the computed masses of the empty, one-box, and two two-box diagrams agreed
with the expected masses 1, 0, 0, and 0.
-/
theorem main : ∀ z z' : ℂ, PositiveParameters z z' → ¬ ∃ ω, IsLimitShape z z' ω := by
  sorry

end OMA.S_mo_206938
