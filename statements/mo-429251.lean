import Mathlib

namespace OMA.S_mo_429251

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def pointSet (n : ℕ) (v : Fin 3 → Plane) : Set Plane :=
  Set.range (fun a : Fin 3 → Fin (n + 1) => ∑ i : Fin 3, ((a i).val : ℝ) • v i)

/-- Solymosi's circle intersection conjecture, MathOverflow 429251
(https://mathoverflow.net/questions/429251/).
For every positive exponent the number of distinct points on a circle
has a bound of that order, uniform in the three vectors and the circle. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 0 < n → ∀ v : Fin 3 → Plane, Function.Injective v → (∀ i, v i ≠ 0) →
        ∀ (center : Plane) (r : ℝ), 0 < r →
          ((pointSet n v ∩ Metric.sphere center r).ncard : ℝ) ≤ C * (n : ℝ) ^ ε := by
  sorry

end OMA.S_mo_429251
