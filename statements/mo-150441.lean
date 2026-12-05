import Mathlib

-- Tom LaGatta, “Probability measures on L^p”, MathOverflow 150441.
-- https://mathoverflow.net/questions/150441
-- Credit: @altock
namespace OMA.S_mo_150441

open MeasureTheory
open scoped ENNReal

/-- Every measurable set invariant modulo null sets under the whole action
has measure zero or has complement of measure zero. -/
def ErgodicFamily {G Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (T : G → Y → Y) : Prop :=
  ∀ A : Set Y, MeasurableSet A → (∀ g, ν (symmDiff A (T g ⁻¹' A)) = 0) →
    ν A = 0 ∨ ν Aᶜ = 0

/-- A basic neighborhood at f. At exponent zero use convergence in measure.
At positive exponents use the usual Lp norm or quasi-norm, including the
essential supremum when p is infinity. -/
noncomputable def basicNh {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    (f : Lp ℝ p μ) (ε : ℝ) (δ : ℝ≥0∞) : Set (Lp ℝ p μ) :=
  if p = 0 then {u | μ {x | ε ≤ ‖(f - u) x‖} < δ} else {u | ‖f - u‖ < ε}

/-- Generate the topology from the usual open-set criterion. At each point
of the set, it must contain a neighborhood given by positive tolerances. -/
noncomputable def lpTopology {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞) :
    TopologicalSpace (Lp ℝ p μ) :=
  TopologicalSpace.generateFrom {U | ∀ f ∈ U, ∃ ε : ℝ, 0 < ε ∧
    ∃ δ : ℝ≥0∞, 0 < δ ∧ basicNh f ε δ ⊆ U}

/-- Choose the precomposition action, one of the two alternatives in the
question. The probability is defined on the Borel sets of the Lp topology. -/
theorem main : ∀ (X G : Type*) [MeasurableSpace X] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G X] (μ : Measure X)
    (h : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ),
    ErgodicFamily μ (fun (g : G) (x : X) => g • x) → ∀ p : ℝ≥0∞,
    letI := lpTopology μ p
    letI := borel (Lp ℝ p μ)
    let T := fun g : G => (Lp.compMeasurePreserving (E := ℝ) (p := p)
      (fun x : X => g • x) (h g) : Lp ℝ p μ → Lp ℝ p μ)
    ∃ ν : Measure (Lp ℝ p μ), IsProbabilityMeasure ν ∧
      (∀ g, Measure.map (T g) ν = ν) ∧ ErgodicFamily ν T := by sorry

end OMA.S_mo_150441
