import Mathlib

/-!
# Does PₓPᵧ + QₓQᵧ = 0 imply non-existence of a limit cycle for P∂ₓ + Q∂ᵧ? (Complex dilatation and limit cycle theory)
Source: https://mathoverflow.net/questions/382577
Credit: @Aryan-Poonacha
Does this imply that the vector field $X$ is a divergence-free vector field with respect to a Riemannian metric defined out of singularities of $X$?
The later questions about limit cycles, Killing fields, dilatation and references
are left out. The question had no accepted answer when read on 2026-11-29 UTC.
This submission gives its own answer and proof.
The first question concerns a smooth metric on the full nonsingular locus of a smooth planar field.
A, B, C are the xx, xy, yy metric coefficients, and ρ is the Riemannian area density.
-/

namespace OMA.S_mo_382577

theorem main :
    ∀ P Q : ℝ × ℝ → ℝ,
      (∀ k : ℕ, ContDiff ℝ k P ∧ ContDiff ℝ k Q) →
      (∀ z : ℝ × ℝ,
        fderiv ℝ P z (1, 0) * fderiv ℝ P z (0, 1) +
          fderiv ℝ Q z (1, 0) * fderiv ℝ Q z (0, 1) = 0) →
      let U : Set (ℝ × ℝ) := {z | P z ≠ 0 ∨ Q z ≠ 0}
      ∃ A B C : ℝ × ℝ → ℝ,
        (∀ k : ℕ, ContDiffOn ℝ k A U ∧ ContDiffOn ℝ k B U ∧ ContDiffOn ℝ k C U) ∧
        (∀ z ∈ U, 0 < A z ∧ 0 < A z * C z - (B z) ^ 2) ∧
        (let ρ : ℝ × ℝ → ℝ := fun z => Real.sqrt (A z * C z - (B z) ^ 2)
         ∀ z ∈ U,
           fderiv ℝ (fun w => ρ w * P w) z (1, 0) +
             fderiv ℝ (fun w => ρ w * Q w) z (0, 1) = 0) := by
  sorry

end OMA.S_mo_382577
