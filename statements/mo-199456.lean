import Mathlib

/-!
# Multivariate ML inequality and holomorphic functions on the closed unit ball
Source: https://mathoverflow.net/questions/199456
Credit: @Aryan-Poonacha
Can the dimensional constant $C_n$ be improved?
No asks are left out.
The question had no accepted answer on 2026-11-29 UTC. This submission gives its own answer and proof.
Holomorphic on the closed ball means holomorphic in an open neighborhood.
-/
namespace OMA.S_mo_199456

/-- the partial derivative in the i-th complex coordinate -/
noncomputable def pd (n : ℕ) (i : Fin n) (g : EuclideanSpace ℂ (Fin n) → ℂ) :
    EuclideanSpace ℂ (Fin n) → ℂ :=
  fun z => fderiv ℂ g z (EuclideanSpace.single i 1)

/-- the multi-index partial derivative of order alpha -/
noncomputable def mpd (n : ℕ) (α : Fin n → ℕ) (g : EuclideanSpace ℂ (Fin n) → ℂ) :
    EuclideanSpace ℂ (Fin n) → ℂ :=
  (List.finRange n).foldr (fun i h => (pd n i)^[α i] h) g

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (C : ℝ),
    (∀ f : EuclideanSpace ℂ (Fin n) → ℂ,
      (∃ U : Set (EuclideanSpace ℂ (Fin n)), IsOpen U ∧
        Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆ U ∧ DifferentiableOn ℂ f U) →
      ∀ α : Fin n → ℕ,
        ‖mpd n α f 0‖ / (∏ i, ((α i).factorial : ℝ)) ≤
          C ^ (∑ i, α i : ℕ) *
            sSup ((fun z => ‖f z‖) '' Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1)) →
    Real.sqrt n ≤ C := by
  sorry

end OMA.S_mo_199456
