import Mathlib

/-!
# Relationship between continuous vector fields and divergence measure fields in dimension ≥ 2

Source: https://mathoverflow.net/questions/370532
Credit: @lucataco

The question: for `Ω ⊆ ℝ^d` with `d ≥ 2` (the asker is mostly interested in the unit ball), a
vector field in `L^p(Ω, ℝ^d)` is a divergence measure field when its distributional divergence
is a Radon measure; `DM^p(Ω)` is the space of these fields. Is it true that every continuous
vector field on `Ω` lies in `DM^p(Ω)`, that is `C(Ω, ℝ^d) ⊆ DM^p(Ω)`?

Status on the page: no answer. In a comment, TaQ suggests the field `(f(x₁) χ(x'), 0)` with a
continuous `f` that is not of bounded variation; the asker agrees in a comment and then asks how
such trivial cases could be excluded, without changing the posted question.

What `main` states (the affirmative claim as asked), with these conventions:
* `Ω` is the open unit ball of `ℝ^d` (`EuclideanSpace ℝ (Fin d)`), the case the asker names;
  `d ≥ 2` and `1 ≤ p ≤ ∞` are arbitrary.
* A continuous field on `Ω` need not lie in `L^p(Ω)` (it may blow up at the boundary), and then
  it fails to be in `DM^p(Ω)` for a reason unrelated to the question, which is about the
  divergence. So `main` only asks about continuous fields that are in `L^p(Ω)`.
* Test functions are the smooth (`C^∞`) real functions with compact support contained in `Ω`.
  For a field `F` and a test function `φ`, the integrand `fderiv ℝ φ x (F x)` is `F(x) · ∇φ(x)`.
* The phrase `the distributional divergence of F is a Radon measure` is read as: there is a signed Radon
  measure `μ` on `Ω` with `∫_Ω F · ∇φ dx = - ∫ φ dμ` for every test function `φ`. A signed Radon
  measure on `Ω` is written as a difference `μ₁ - μ₂` of two Borel measures that are finite on
  every compact subset of `Ω`. This is the weakest usual reading (some authors also ask that the
  total variation of the divergence on `Ω` be finite, which only makes `DM^p` smaller).
Nothing else in the question is left out; the asker's later wish (in comments) to exclude
fields like the one above is not part of the posted question and is not stated.
-/

namespace OMA.S_mo_370532

open MeasureTheory Metric

/-- The ambient space `ℝ^d`. -/
abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The domain `Ω`: the open unit ball of `ℝ^d`. -/
abbrev Ω (d : ℕ) : Set (E d) := ball (0 : E d) 1

/-- `φ` is a test function on `Ω`: smooth, with compact support contained in `Ω`. -/
def IsTestFunction (d : ℕ) (φ : E d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω d

/-- The distributional divergence of `F` on `Ω` is a signed Radon measure `μ₁ - μ₂` on `Ω`:
`∫_Ω F · ∇φ = - (∫ φ dμ₁ - ∫ φ dμ₂)` for every test function `φ`, where `μ₁` and `μ₂` are
finite on every compact subset of `Ω`. -/
def DivIsRadonMeasure (d : ℕ) (F : E d → E d) : Prop :=
  ∃ μ₁ μ₂ : Measure (E d),
    (∀ K : Set (E d), IsCompact K → K ⊆ Ω d → μ₁ K < ⊤ ∧ μ₂ K < ⊤) ∧
    ∀ φ : E d → ℝ, IsTestFunction d φ →
      ∫ x in Ω d, fderiv ℝ φ x (F x) = -((∫ x, φ x ∂μ₁) - ∫ x, φ x ∂μ₂)

/-- `F` is a divergence measure field of class `p` on `Ω`: `F ∈ L^p(Ω, ℝ^d)` and its
distributional divergence is a Radon measure on `Ω`. -/
def IsDivMeasureField (d : ℕ) (p : ENNReal) (F : E d → E d) : Prop :=
  MemLp F p (volume.restrict (Ω d)) ∧ DivIsRadonMeasure d F

/-- The claim asked about: for `d ≥ 2` and `1 ≤ p ≤ ∞`, every continuous vector field on the unit
ball `Ω` that lies in `L^p(Ω)` is a divergence measure field, i.e. `C(Ω, ℝ^d) ⊆ DM^p(Ω)`. -/
theorem main :
    ∀ d : ℕ, 2 ≤ d → ∀ p : ENNReal, 1 ≤ p → ∀ F : E d → E d,
      ContinuousOn F (Ω d) → MemLp F p (volume.restrict (Ω d)) → IsDivMeasureField d p F := by
  sorry

end OMA.S_mo_370532
