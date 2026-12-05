import Mathlib

/-!
# Extracting particles from a determinantal point process

Source: https://mathoverflow.net/questions/87686
Credit: @pq321

We state a negative answer with three particles and the rank set {1,3}.
For disjoint measurable supports of positive finite length, their normalized
indicators are orthonormal. The resulting rank-three projection process draws
one independent uniform point from each support. Its two surviving extremes
are tested against the full class of rank-two biorthogonal projection laws.
-/

namespace OMA.S_mo_87686

open MeasureTheory Set
noncomputable section

/-- Length of the portion of the third support between two endpoints. -/
def middleMass (s : Set ℝ) (x y : ℝ) : ℝ :=
  volume.real (s ∩ Ioo (min x y) (max x y))

/-- Contribution when the two displayed points come from A and B, in either order. -/
def contribution (A B C : Set ℝ) (x y : ℝ) : ℝ := by
  classical
  exact if (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) then middleMass C x y else 0

/-- The symmetric two-point intensity of the minimum and maximum.
For each possible middle colour, integrate its uniform density between x and y. -/
def extremeIntensity (A B C : Set ℝ) (x y : ℝ) : ℝ :=
  (contribution A B C x y + contribution A C B x y + contribution B C A x y) /
    (volume.real A * volume.real B * volume.real C)

/-- A two-particle finite-rank projection has joint intensity equal to a product
of two 2-by-2 evaluation determinants. Orthogonal projections use identical
left and right functions. Allowing arbitrary functions only enlarges the class. -/
def rankTwo (a b c d : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (a x * b y - b x * a y) * (c x * d y - d x * c y)

theorem main : ∃ A B C : Set ℝ,
    MeasurableSet A ∧ MeasurableSet B ∧ MeasurableSet C ∧
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
    0 < volume.real A ∧ 0 < volume.real B ∧ 0 < volume.real C ∧
    ¬ ∃ a b c d : ℝ → ℝ, ∀ᵐ x ∂volume, ∀ᵐ y ∂volume,
      extremeIntensity A B C x y = rankTwo a b c d x y := by
  sorry

end
end OMA.S_mo_87686
