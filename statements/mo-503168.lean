import Mathlib

/-!
# Inequality for Cauchy surface area formula

Source: https://mathoverflow.net/questions/503168 (Lekh Bhatia, 2025-10-28).

For a convex body `E ⊂ ℝⁿ`, Cauchy's surface area formula states that
`|∂E| = (1 / ω_{n-1}) ∫_{S^{n-1}} |π_u(E)| dσ(u)`.
The question asks for what classes of non-convex sets an inequality
`C_n |∂E| ≥ (1 / ω_{n-1}) ∫_{S^{n-1}} |π_u(E)| dσ(u)` holds and how small `C_n` can be,
noting the trivial bound `C_n = κ_{n-1} / ω_{n-1}` (which in dimension `n = 2` is `π`).

In dimension `n = 2` (`ω_1 = 2`), identifying `u(θ) = (cos θ, sin θ)` and measuring `|∂E|` by
1-dimensional Hausdorff measure `μH[1] (frontier E)`:
1. For any (possibly non-convex, disconnected, or overlapping) finite union `E` of non-degenerate
   closed axis-aligned rectangles, `C_2 = 1` holds: `μH[1] (frontier E) < ⊤` and
   `(1 / 2) ∫ θ in 0..(2π), |π_{u(θ)}(E)| dθ ≤ (μH[1] (frontier E)).toReal`.
2. `C_2 = 1` is sharp even on convex bodies, with equality `4 = 4` on the unit square `[0, 1]²`.
3. Without regularity (`E = closure (interior E)`), `C_2 = 1` fails and `C_2 ≥ 2` is forced,
   as shown by the unit segment `[0, 1] × {0}` which has Cauchy integral `2` and boundary measure `1`.
-/

namespace OMA.S_mo_503168

open MeasureTheory

/-- Orthogonal projection of `E ⊆ ℝ²` onto the line orthogonal to `(cos θ, sin θ)`. -/
def proj (E : Set (EuclideanSpace ℝ (Fin 2))) (θ : ℝ) : Set ℝ :=
  (fun x : EuclideanSpace ℝ (Fin 2) => -Real.sin θ * x 0 + Real.cos θ * x 1) '' E

/-- The 2-dimensional Cauchy surface area integral `(1 / ω_1) ∫_{S^1} |π_u(E)| dσ(u)`,
where `ω_1 = 2`. -/
noncomputable def cauchyArea2D (E : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), volume.real (proj E θ)

/-- Sharp 2D Cauchy surface area inequalities for non-convex finite unions of rectangles (`C_2 = 1`),
equality on the unit square, and the `C_2 = 2` necessity counterexample on a line segment. -/
theorem main :
    (∀ (k : ℕ) (a b c d : Fin k → ℝ),
      (∀ i, a i < b i) → (∀ i, c i < d i) →
      let E : Set (EuclideanSpace ℝ (Fin 2)) :=
        ⋃ i : Fin k, {x | x 0 ∈ Set.Icc (a i) (b i) ∧ x 1 ∈ Set.Icc (c i) (d i)};
      μH[1] (frontier E) < ⊤ ∧ cauchyArea2D E ≤ (μH[1] (frontier E)).toReal) ∧
    (let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
        {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1};
      cauchyArea2D Q = 4 ∧ (μH[1] (frontier Q)).toReal = 4) ∧
    (let L : Set (EuclideanSpace ℝ (Fin 2)) :=
        {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 = 0};
      cauchyArea2D L = 2 ∧ (μH[1] (frontier L)).toReal = 1) := by
  sorry

end OMA.S_mo_503168
