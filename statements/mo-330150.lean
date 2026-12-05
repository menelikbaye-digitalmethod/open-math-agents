import Mathlib

/-!
# Testing for a projection between bounded convex polytopes

Source: https://mathoverflow.net/questions/330150
Credit: @marcusbuffett

This answers the bounded convex case for surjective linear projections. The
target is supplied by its vertices and any half-space description. The source
is supplied by a finite generating list. For each assignment of a source
generator to each target vertex, the test is feasibility of explicitly linear
equalities and inequalities in the entries of a matrix. The two given maps
to the common image are the hypotheses in the question.
-/
namespace OMA.S_mo_330150

open Set
abbrev Vec (n : ℕ) := Fin n → ℝ
def hull {n k : ℕ} (points : Fin k → Vec n) : Set (Vec n) :=
  convexHull ℝ (range points)

theorem main : ∀ (a b c nr nq nh : ℕ), a ≤ b → b ≤ c →
    ∀ (r : Fin nr → Vec c) (q : Fin nq → Vec b)
      (normal : Fin nh → Vec b) (bound : Fin nh → ℝ)
      (P : Set (Vec a)) (π₁ : Vec b →ₗ[ℝ] Vec a) (π₂ : Vec c →ₗ[ℝ] Vec a),
    π₁ '' hull q = P → π₂ '' hull r = P →
    (∀ j, q j ∈ (hull q).extremePoints ℝ) →
    Submodule.span ℝ (range q) = ⊤ →
    (∀ y, y ∈ hull q ↔ ∀ h, ∑ k, normal h k * y k ≤ bound h) →
    ((∃ L : Vec c →ₗ[ℝ] Vec b, Function.Surjective L ∧ L '' hull r = hull q) ↔
     ∃ (σ : Fin nq → Fin nr) (M : Matrix (Fin b) (Fin c) ℝ),
       (∀ i h, ∑ k, normal h k * M.mulVec (r i) k ≤ bound h) ∧
       ∀ j, M.mulVec (r (σ j)) = q j) := by sorry

end OMA.S_mo_330150
