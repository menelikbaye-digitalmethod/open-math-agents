import Mathlib

/-!
# Signed admissible regions and 2-adic area obstructions for perfect triangles

Source: arXiv:2611.30430 (Qizhen Wang), Theorem A (with Proposition 2.2 and Definition 3.1).
Credit: @marcusbuffett

Buchholz's parametrization (2.2) of triangles with two rational medians is
`A₀ = -2φθ² + (-φ² + 2φ + 1)θ + 1 - φ²`, `B₀ = (φ - 1)θ² + 2(φ² + φ)θ + 1 - φ`,
`C₀ = (φ + 1)θ² + (-φ² + 2φ + 1)θ + φ² - φ`, with doubled medians
`K₀ = 2θ² + (3φ² + 2φ + 1)θ - (φ - 1)²` and `L₀ = (3φ + 1)θ² + 2(1 - φ)θ + (1 - φ)(1 + 2φ)`
(2.3), mixed factor `G = (3φ + 1)θ + 1 - φ` (2.4), Heron product
`Q(a, b, c) = (a + b + c)(-a + b + c)(a - b + c)(a + b - c)` (2.1) and Heron polynomial
`H(θ, φ) = Q(A₀, B₀, C₀)`.

Definition 3.1: `(θ, φ) ∈ ℝ²` is directly admissible if `A₀, B₀, C₀` satisfy the three strict
triangle inequalities, and signed admissible if `|A₀|, |B₀|, |C₀|` are the sides of a
non-degenerate triangle.

Theorem A. `H = 16 φ(1 - φ)(1 + φ) θ(θ - 1)(θ + 1) G (φ - θ - 1)(θ + 2φ + 1)(φ + 2θ - 1)`, and
(1) the signed admissible region is `{H > 0}`;
(2) the direct admissible region is the union of the three open quadrilaterals with vertices
`(0,1), (1/2,0), (1,0), (1,1)` (the Buchholz–Rathbun region `F`), `(-1,-1), (0,-1), (0,-1/2), (-1,0)`
and `(0,0), (1/2,0), (1,-1), (0,-1/2)`;
(3) concerns the sixteen parameter points of Proposition 3.4 and is not formalized here.

The three quadrilaterals are convex; each open quadrilateral is written below as the intersection
of the four open half-planes bounded by its edges. Proposition 3.3 also records
`D ∩ (0,1)² = F = {0 < θ < 1, 0 < φ < 1, φ + 2θ > 1}`, and Proposition 2.2 (1) gives the two rational
doubled medians; both are included.
-/

namespace OMA.S_arxiv_2611_30430

/-- Buchholz's parametrized side `A₀(θ, φ)` (2.2). -/
def A₀ (θ φ : ℝ) : ℝ := -2 * φ * θ ^ 2 + (-φ ^ 2 + 2 * φ + 1) * θ + 1 - φ ^ 2

/-- Buchholz's parametrized side `B₀(θ, φ)` (2.2). -/
def B₀ (θ φ : ℝ) : ℝ := (φ - 1) * θ ^ 2 + 2 * (φ ^ 2 + φ) * θ + 1 - φ

/-- Buchholz's parametrized side `C₀(θ, φ)` (2.2). -/
def C₀ (θ φ : ℝ) : ℝ := (φ + 1) * θ ^ 2 + (-φ ^ 2 + 2 * φ + 1) * θ + φ ^ 2 - φ

/-- The doubled median `K₀(θ, φ)` (2.3). -/
def K₀ (θ φ : ℝ) : ℝ := 2 * θ ^ 2 + (3 * φ ^ 2 + 2 * φ + 1) * θ - (φ - 1) ^ 2

/-- The doubled median `L₀(θ, φ)` (2.3). -/
def L₀ (θ φ : ℝ) : ℝ := (3 * φ + 1) * θ ^ 2 + 2 * (1 - φ) * θ + (1 - φ) * (1 + 2 * φ)

/-- The mixed factor `G(θ, φ)` (2.4). -/
def G (θ φ : ℝ) : ℝ := (3 * φ + 1) * θ + 1 - φ

/-- The Heron product `Q(a, b, c)` (2.1). -/
def heronQ (a b c : ℝ) : ℝ := (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)

/-- The Heron polynomial `H(θ, φ) = Q(A₀, B₀, C₀)` of the parametrization. -/
def H (θ φ : ℝ) : ℝ := heronQ (A₀ θ φ) (B₀ θ φ) (C₀ θ φ)

/-- `a, b, c` are the side lengths of a non-degenerate triangle. -/
def IsNondegTriangle (a b c : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a < b + c ∧ b < a + c ∧ c < a + b

/-- Definition 3.1: direct admissibility (the strict triangle inequalities for `A₀, B₀, C₀`). -/
def DirectlyAdmissible (θ φ : ℝ) : Prop :=
  A₀ θ φ < B₀ θ φ + C₀ θ φ ∧ B₀ θ φ < A₀ θ φ + C₀ θ φ ∧ C₀ θ φ < A₀ θ φ + B₀ θ φ

/-- Definition 3.1: signed admissibility (`|A₀|, |B₀|, |C₀|` form a non-degenerate triangle). -/
def SignedAdmissible (θ φ : ℝ) : Prop :=
  IsNondegTriangle |A₀ θ φ| |B₀ θ φ| |C₀ θ φ|

/-- Open quadrilateral `F` with vertices `(0,1), (1/2,0), (1,0), (1,1)` (Buchholz–Rathbun). -/
def InF (θ φ : ℝ) : Prop := 1 < φ + 2 * θ ∧ 0 < φ ∧ θ < 1 ∧ φ < 1

/-- Open quadrilateral `D₂` with vertices `(-1,-1), (0,-1), (0,-1/2), (-1,0)`. -/
def InD₂ (θ φ : ℝ) : Prop := -1 < φ ∧ θ < 0 ∧ φ < -(θ + 1) / 2 ∧ -1 < θ

/-- Open quadrilateral `D₃` with vertices `(0,0), (1/2,0), (1,-1), (0,-1/2)`. -/
def InD₃ (θ φ : ℝ) : Prop := φ < 0 ∧ φ < 1 - 2 * θ ∧ -(θ + 1) / 2 < φ ∧ 0 < θ

/-- Theorem A of arXiv:2611.30430 (factorization, parts (1) and (2)), together with
Proposition 2.2 (1) and the last statement of Proposition 3.3. -/
theorem main :
    (∀ θ φ : ℝ, 2 * B₀ θ φ ^ 2 + 2 * C₀ θ φ ^ 2 - A₀ θ φ ^ 2 = K₀ θ φ ^ 2 ∧
      2 * A₀ θ φ ^ 2 + 2 * C₀ θ φ ^ 2 - B₀ θ φ ^ 2 = L₀ θ φ ^ 2) ∧
    (∀ θ φ : ℝ, H θ φ = 16 * φ * (1 - φ) * (1 + φ) * θ * (θ - 1) * (θ + 1) * G θ φ *
      (φ - θ - 1) * (θ + 2 * φ + 1) * (φ + 2 * θ - 1)) ∧
    (∀ θ φ : ℝ, SignedAdmissible θ φ ↔ 0 < H θ φ) ∧
    (∀ θ φ : ℝ, DirectlyAdmissible θ φ ↔ InF θ φ ∨ InD₂ θ φ ∨ InD₃ θ φ) ∧
    (∀ θ φ : ℝ, (DirectlyAdmissible θ φ ∧ 0 < θ ∧ θ < 1 ∧ 0 < φ ∧ φ < 1) ↔
      (0 < θ ∧ θ < 1 ∧ 0 < φ ∧ φ < 1 ∧ 1 < φ + 2 * θ)) := by
  sorry

end OMA.S_arxiv_2611_30430
