import Mathlib

/-! # Differentiation of Logarithm Map in Riemannian Geometry
https://mathoverflow.net/questions/111070 -/

namespace OMA.S_mo_111070

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The ambient vector representing the Riemannian logarithm on the unit round
sphere, for nonantipodal points. The diagonal value is zero. -/
noncomputable def sphereLog (p q : E) : E :=
  let c := ∑ i : Fin 3, p i * q i
  let θ := Real.arccos c
  if p = q then 0 else (θ / Real.sin θ) • (q - c • p)

/-- The proposed uniform bound specialized to the unit round sphere with its
standard isometric embedding in Euclidean three-space. Time is taken in the
interior of the interval, and the curves are smooth ambient maps. -/
theorem main :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ p q : ℝ → E, ContDiff ℝ ⊤ p → ContDiff ℝ ⊤ q →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖p s‖ = 1 ∧ ‖q s‖ = 1 ∧ ‖p s - q s‖ < δ) →
        ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt (fun s => sphereLog (p s) (q s))
            (deriv (fun s => sphereLog (p s) (q s)) t) t ∧
          ‖deriv (fun s => sphereLog (p s) (q s)) t‖ ≤
            C * (‖deriv p t - deriv q t‖ + ‖p t - q t‖) := by
  sorry

end OMA.S_mo_111070
