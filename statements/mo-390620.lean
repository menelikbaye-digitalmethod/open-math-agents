import Mathlib

/-!
# Convexity of integral trajectories of a rational vector field

Source: https://mathoverflow.net/questions/390620 (Per Alexandersson, 2021-04-19; CC BY-SA).
Credit: @Toolbloxindex

“Is it possible that we go from non-convex back to convex again?” For a complex
vector field of the form $R(z) = \alpha i z + \sum_{j=1}^k c_j/(z-r_j)$ with all
parameters real, the question asks whether a non-convex closed integral curve can
strictly enclose a convex closed integral curve, with both enclosing every zero
and pole in the complex plane in their interiors.

Conventions: The number of summands is a natural number, and `Fin k` indexes the
terms of the sum. All parameters and the time variable are real. Equal real
locations are grouped by summing their residues, and a location with nonzero
total residue is a pole. The field is evaluated only away from these poles, with
removable singularities filled in. Zeros are zeros of this field on its domain.
A closed trajectory has a positive period, is injective on the half-open period
interval, and satisfies the ODE via `HasDerivAt`. The interior of its image is the
bounded component of the complement, expressed using `connectedComponentIn` and
`Bornology.IsBounded`. Convexity means `Convex ℝ` of that interior. Strict
enclosure means the entire inner trace is in the outer interior.

Not stated here: The description of near-circular large trajectories, the first
loss of convexity, the illustration, or the existence of a smallest or limiting
trajectory.
-/

namespace OMA.S_mo_390620

open scoped BigOperators Classical

/-- The sum of the residues of all terms at the location `x`. -/
def totalResidue {k : ℕ} {A : Type*} [DecidableEq A] [AddCommMonoid A]
    (c r : Fin k → A) (x : A) : A :=
  ∑ j : Fin k, if r j = x then c j else 0

/-- The locations with nonzero total residue after combining terms with equal locations. -/
def poleLocations {k : ℕ} {A : Type*} [DecidableEq A] [AddCommMonoid A]
    (c r : Fin k → A) : Finset A :=
  (Finset.univ.image r).filter fun x => totalResidue c r x ≠ 0

/-- The domain of the rational vector field in the complex plane. -/
noncomputable def regularPoints {k : ℕ} (c r : Fin k → ℝ) : Set ℂ :=
  (Complex.ofReal '' (↑(poleLocations c r) : Set ℝ))ᶜ

/-- The rational vector field evaluated at a point in its domain. -/
noncomputable def vectorField {k : ℕ} (α : ℝ) (c r : Fin k → ℝ)
    (z : regularPoints c r) : ℂ :=
  (α : ℂ) * Complex.I * z.val +
    ∑ x ∈ poleLocations c r, Complex.ofReal (totalResidue c r x) / (z.val - (x : ℂ))

/-- The interior enclosed by a simple closed trajectory. -/
def enclosedRegion (γ : ℝ → ℂ) : Set ℂ :=
  {z | z ∉ Set.range γ ∧ Bornology.IsBounded (connectedComponentIn (Set.range γ)ᶜ z)}

/-- A closed integral curve whose interior contains every finite zero and pole. -/
def IsEnclosingOrbit {k : ℕ} (α : ℝ) (c r : Fin k → ℝ) (γ : ℝ → ℂ) : Prop :=
  (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T ∧ Set.InjOn γ (Set.Ico 0 T)) ∧
  (∀ t : ℝ, ∃ h : γ t ∈ regularPoints c r,
    HasDerivAt γ (vectorField α c r ⟨γ t, h⟩) t) ∧
  (∀ z : ℂ, (z ∉ regularPoints c r → z ∈ enclosedRegion γ)) ∧
  (∀ z : regularPoints c r, (vectorField α c r z = 0 → z.val ∈ enclosedRegion γ))

theorem main :
    ∃ (k : ℕ) (α : ℝ) (c r : Fin k → ℝ) (γ : ℝ → ℂ),
      IsEnclosingOrbit α c r γ ∧ ¬ Convex ℝ (enclosedRegion γ) ∧
      ∃ γstar : ℝ → ℂ,
        IsEnclosingOrbit α c r γstar ∧ Set.range γstar ⊆ enclosedRegion γ ∧
        Convex ℝ (enclosedRegion γstar) := by sorry

end OMA.S_mo_390620
