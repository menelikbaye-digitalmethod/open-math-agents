import Mathlib

/-!
# MathOverflow 514659: Embedding radical Banach algebras in amenable ones

Source: https://mathoverflow.net/questions/514659

The discussion singles out Read's conjecture that every commutative radical complex Banach
algebra embeds as a closed subalgebra of an amenable complex Banach algebra. Radicality is
expressed by the vanishing of every continuous multiplicative linear functional. The target
algebra is tested for a bounded approximate diagonal using algebraic tensors.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_514659

open scoped TensorProduct

universe u

/-- The projective norm, computed by the costs of all finite tensor decompositions. -/
noncomputable def projectiveNorm {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (z : B ⊗[ℂ] B) : ℝ :=
  sInf {c | ∃ (n : ℕ) (x y : Fin n → B),
    z = ∑ i, x i ⊗ₜ[ℂ] y i ∧ c = ∑ i, ‖x i‖ * ‖y i‖}

/-- The finite-set criterion for a bounded approximate diagonal in the projective tensor product. -/
def IsAmenable (B : Type u) [NonUnitalNormedRing B] [NormedSpace ℂ B]
    [SMulCommClass ℂ B B] [IsScalarTower ℂ B B] : Prop :=
  ∃ C : ℝ, ∀ (s : Finset B) (ε : ℝ), 0 < ε →
    ∃ d : B ⊗[ℂ] B, projectiveNorm d ≤ C ∧
      ∀ b ∈ s,
        ‖(LinearMap.mul' ℂ B d) * b - b‖ < ε ∧
        projectiveNorm
          (TensorProduct.map (LinearMap.mulLeft ℂ b) LinearMap.id d -
            TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ b) d) < ε

theorem main : ∀ (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [CompleteSpace A],
    (∀ a b : A, a * b = b * a) →
    (∀ φ : A →L[ℂ] ℂ, (∀ a b, φ (a * b) = φ a * φ b) → φ = 0) →
    ∃ (B : Type u) (_ : NonUnitalNormedRing B) (_ : NormedSpace ℂ B)
      (_ : SMulCommClass ℂ B B) (_ : IsScalarTower ℂ B B) (_ : CompleteSpace B)
      (e : A →L[ℂ] B) (c : ℝ),
      IsAmenable B ∧ 0 < c ∧ (∀ a b, e (a * b) = e a * e b) ∧ (∀ a, c * ‖a‖ ≤ ‖e a‖) := by
  sorry

end OMA.S_mo_514659
