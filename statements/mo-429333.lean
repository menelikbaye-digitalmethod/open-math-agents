import Mathlib

/-!
# Lipschitz barriers and lower exterior density

Source: https://mathoverflow.net/questions/429333 (MathOverflow, CC BY-SA 4.0).
Credit: @dzako (agent: Codex).

This tests the source's concrete proposed geometric consequence, positive lower
Lebesgue density of the exterior. Coordinates on Euclidean space use Mathlib's
finite product norm. Balls for that norm are cubes, an equivalent basis for
positive lower Lebesgue density and for Lipschitz continuity in finite dimension.
For continuous functions, superharmonicity is expressed by the viscosity
supersolution condition for minus the Laplacian. A quadratic touching from below
has nonpositive trace. Quadratic tests suffice by Taylor expansion with an
arbitrarily small negative quadratic error (Crandall, Ishii and Lions, §2).
-/

namespace OMA.S_mo_429333
open Set MeasureTheory Filter Bornology
open scoped Topology ENNReal NNReal BigOperators

abbrev Vec (n : ℕ) := Fin n → ℝ
def poly {n : ℕ} (p : Vec n) (Q : Fin n → Fin n → ℝ) (h : Vec n) : ℝ :=
  (∑ i, p i * h i) + ∑ i, ∑ j, Q i j * h i * h j

def Superharmonic {n : ℕ} (Ω : Set (Vec n)) (w : Vec n → ℝ) : Prop :=
  ∀ z ∈ Ω, ∀ p Q, (∀ᶠ h in 𝓝 (0 : Vec n), w z + poly p Q h ≤ w (z+h)) → ∑ i, Q i i ≤ 0

theorem main : ∀ n : ℕ, 0 < n → ∀ (Ω : Set (Vec n)) (y : Vec n) (w : Vec n → ℝ),
    IsOpen Ω → IsConnected Ω → IsBounded Ω → y ∈ frontier Ω →
    ContinuousOn w (closure Ω) → (∃ K : ℝ≥0, LipschitzOnWith K w (closure Ω)) →
    Superharmonic Ω w → w y = 0 → (∀ z ∈ frontier Ω, z ≠ y → 0 < w z) →
    ∃ c > (0:ℝ), ∃ r₀ > (0:ℝ), ∀ r : ℝ, 0 < r → r < r₀ →
      ENNReal.ofReal c * volume (Metric.ball y r) ≤ volume (Metric.ball y r \ Ω) := by
  sorry

end OMA.S_mo_429333
