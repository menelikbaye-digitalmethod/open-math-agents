import Mathlib

/-!
# Reflexive symmetrically amenable Banach algebras

Source: https://mathoverflow.net/questions/485169

A bounded symmetric approximate diagonal can be tested on finite subsets of the algebra.
Algebraic tensors suffice for this test by density in the completed projective tensor
product and by symmetrizing the approximants. Reflexivity means that the canonical map
into the continuous bidual is surjective.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_485169

open scoped TensorProduct

universe u

/-- The projective seminorm of an algebraic tensor, via its finite decompositions. -/
noncomputable def projectiveNorm {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (z : A ⊗[ℂ] A) : ℝ :=
  sInf {c | ∃ (n : ℕ) (x y : Fin n → A),
    z = ∑ i, x i ⊗ₜ[ℂ] y i ∧ c = ∑ i, ‖x i‖ * ‖y i‖}

/-- The finite-set criterion for a bounded symmetric approximate diagonal. -/
def SymmetricallyAmenable (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] : Prop :=
  ∃ C : ℝ, ∀ (s : Finset A) (ε : ℝ), 0 < ε →
    ∃ d : A ⊗[ℂ] A, projectiveNorm d ≤ C ∧ TensorProduct.comm ℂ A A d = d ∧
      ∀ a ∈ s,
        ‖(LinearMap.mul' ℂ A d) * a - a‖ < ε ∧
        projectiveNorm
          (TensorProduct.map (LinearMap.mulLeft ℂ a) LinearMap.id d -
            TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ a) d) < ε

theorem main :
    ∀ (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A] [SMulCommClass ℂ A A]
      [IsScalarTower ℂ A A] [CompleteSpace A],
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ A) →
      SymmetricallyAmenable A → FiniteDimensional ℂ A := by
  sorry

end OMA.S_mo_485169
