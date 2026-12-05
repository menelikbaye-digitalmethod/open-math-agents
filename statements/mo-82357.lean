import Mathlib

/-!
# A boundary-preserving map on the unit disk

Source: https://mathoverflow.net/questions/82357

Given a closed unit ball `D^n` and a continuous map `f : D^n → D^n` that restricts to the
identity on the boundary `∂D^n = Metric.sphere 0 1`, and a subset `C ⊆ D^n`, does there always
exist a continuous map `g : C → f ⁻¹' C` restricting to the identity on `C ∩ ∂D^n`?

In topology, a map between spaces means a continuous map; `main` states the affirmative claim for
every `n : ℕ`, `f`, and `C`. A disproof constructs a counterexample in `D^2` using a topologist's
sine curve.
-/

namespace OMA.S_mo_82357

/-- Claim of MathOverflow 82357: for every `n : ℕ`, every boundary-fixing continuous self-map `f`
of the closed unit ball `D^n`, and every subset `C ⊆ D^n`, there exists a continuous map
`g : C → f ⁻¹' C` fixing `C ∩ ∂D^n`. -/
theorem main :
    ∀ (n : ℕ)
      (f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      Continuous f →
      (∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        x.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → f x = x) →
      ∀ C : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
        ∃ g : C → ↥(f ⁻¹' C),
          Continuous g ∧
          ∀ x : C, x.1.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → (g x).1 = x.1 := by
  sorry

end OMA.S_mo_82357
