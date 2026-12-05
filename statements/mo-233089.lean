import Mathlib

/-!
# Eigenvalue perturbation of a symmetric matrix by a random orthogonal projection

Source: https://mathoverflow.net/questions/233089
Credit: @Aryan-Poonacha
Ask: The event $\mu=0$ occurs with probability zero.
Yes, for sufficiently large dimension and rank growing at least linearly.
I read the question and its displayed comments on 2026-11-29 UTC. There was
no accepted answer. Richard Zhang's comment of 2016-03-10 gives the answer
and the orthogonality argument using the first column. Only the Lean
formalization is this submission's own. The expectation and concentration
questions are left out.

Use dimension n+1 to index positive dimensions. Every real symmetric matrix
with simple spectrum has an orthonormal eigenbasis b with strictly increasing
eigenvalues d. Its least eigenvalue is d 0. The least eigenvalue after adding
the projection is the infimum of its quadratic form on the unit sphere.
The uniform law on orthonormal frames is characterized by orthogonal invariance.
-/

namespace OMA.S_mo_233089

open Filter MeasureTheory
open scoped BigOperators InnerProductSpace

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

noncomputable def energy {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ (Space n))
    (d : Fin (n + 1) → ℝ) (u : Fin (n + 1) → Space n) (r : ℕ) (x : Space n) : ℝ :=
  (∑ i, d i * ⟪b i, x⟫_ℝ ^ 2) +
    ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => i.val < r),
      ⟪u j, x⟫_ℝ ^ 2

theorem main :
    ∀ m : ℕ → ℕ, (∀ k, m k ≤ k) →
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ≤ (m k : ℝ)) →
    ∀ᶠ n : ℕ in atTop,
      ∀ (b : OrthonormalBasis (Fin (n + 1)) ℝ (Space n)) (d : Fin (n + 1) → ℝ),
        StrictMono d →
        ∀ ν : Measure (Fin (n + 1) → Space n), IsProbabilityMeasure ν →
          (∀ᵐ u ∂ν, Orthonormal ℝ u) →
          (∀ R : Space n ≃ₗᵢ[ℝ] Space n,
            Measure.map (fun u : Fin (n + 1) → Space n => fun i => R (u i)) ν = ν) →
          ν {u | sInf (energy b d u (m (n + 1)) '' {x | ‖x‖ = 1}) - d 0 = 0} = 0 := by
  sorry

end OMA.S_mo_233089
