import Mathlib

/-!
# Universality in the class of separable Banach algebras

Source: https://mathoverflow.net/questions/390619
Credit: @jwr404

We formalize the first question of the post for complex Banach algebras: does there exist a
separable complex Banach algebra `U` such that every separable complex Banach algebra `A`
admits a continuous algebra homomorphism `φ : A →ₙₐ[ℂ] U` that is bounded below
(`∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖φ x‖`)? (We use `NonUnitalAlgHom` so embeddings need not preserve
a unit, and leave out the second bullet restricting to commutative Banach algebras.)
-/

namespace OMA.S_mo_390619

theorem main :
    ∃ (U : Type)
      (instRU : NormedRing U) (instAU : NormedAlgebra ℂ U)
      (instCU : CompleteSpace U) (instSepU : TopologicalSpace.SeparableSpace U),
      letI := instRU; letI := instAU; letI := instCU; letI := instSepU
      ∀ (A : Type)
        [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
        [TopologicalSpace.SeparableSpace A],
        ∃ (φ : A →ₙₐ[ℂ] U) (c : ℝ),
          Continuous φ ∧ 0 < c ∧ ∀ x : A, c * ‖x‖ ≤ ‖φ x‖ := by
  sorry

end OMA.S_mo_390619
