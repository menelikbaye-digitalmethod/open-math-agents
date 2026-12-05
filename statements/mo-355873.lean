import Mathlib

/-! Source: https://mathoverflow.net/questions/355873 -/

namespace OMA.S_mo_355873

/-- Each power-basis coordinate is bounded by the reciprocal of the
distance from the corresponding basis vector to the hyperplane on
which that coordinate is zero. This gives an explicit common bound
by taking the maximum of these finitely many reciprocals. -/
theorem main :
    ∀ (K L : Type) [NontriviallyNormedField K] [CompleteSpace K] [NormedField L]
      [NormedAlgebra K L] (B : PowerBasis K L),
      ∀ i : Fin B.dim,
        0 < Metric.infDist (B.basis i) ((B.basis.coord i).ker : Set L) ∧
        ∀ a : Fin B.dim → K,
          ‖a i‖ ≤ (Metric.infDist (B.basis i) ((B.basis.coord i).ker : Set L))⁻¹ *
            ‖∑ j, a j • B.gen ^ (j : ℕ)‖ := by sorry

end OMA.S_mo_355873
