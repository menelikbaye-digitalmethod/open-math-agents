import Mathlib

/-!
# Morphism of von Neumann Algebras

Source: https://mathoverflow.net/questions/76009 (user12806, 20 September 2011).
Credit: @Andyi955

The question asks:
Is there a counterexample to the statement that for any two von Neumann algebras `A, B`, every
morphism `A → B` of `C⋆`-algebras is a `W⋆`-homomorphism (that is, continuous for the weak-star
topologies `σ(A, A_*)` and `σ(B, B_*)`, where `A_*` and `B_*` are the preduals)?

Conventions:
* By Sakai's theorem, a complex unital `C⋆`-algebra `A` is a von Neumann (`W⋆`) algebra if and only
  if it admits a Banach space predual `A_*` together with a complex-linear isometric equivalence
  `eA : StrongDual ℂ A_* ≃ₗᵢ[ℂ] A`; moreover, the predual and hence the weak-star topology
  `σ(A, A_*)` are uniquely determined up to canonical isomorphism.
* A morphism of `C⋆`-algebras is formalized as a unital `⋆`-algebra homomorphism `φ : A →⋆ₐ[ℂ] B`
  (every such map between `C⋆`-algebras is automatically norm-contractive and continuous).
* Continuity from `(A, σ(A, A_*))` to `(B, σ(B, B_*))` is expressed directly via `WeakDual`,
  which carries the weak-star topology `σ(X^*, X)`.
-/

namespace OMA.S_mo_76009

/-- A unital `⋆`-algebra homomorphism `φ : A →⋆ₐ[ℂ] B` between `W⋆`-algebras with Banach preduals
`A_pre` and `B_pre` (identified via complex-linear isometric equivalences `eA` and `eB`) is a
`W⋆`-homomorphism when it is continuous from `(A, σ(A, A_pre))` to `(B, σ(B, B_pre))`. -/
def IsWStarHom {A B A_pre B_pre : Type}
    [CStarAlgebra A] [CStarAlgebra B]
    [NormedAddCommGroup A_pre] [NormedSpace ℂ A_pre] [CompleteSpace A_pre]
    [NormedAddCommGroup B_pre] [NormedSpace ℂ B_pre] [CompleteSpace B_pre]
    (eA : StrongDual ℂ A_pre ≃ₗᵢ[ℂ] A) (eB : StrongDual ℂ B_pre ≃ₗᵢ[ℂ] B)
    (φ : A →⋆ₐ[ℂ] B) : Prop :=
  Continuous fun x : WeakDual ℂ A_pre =>
    StrongDual.toWeakDual (eB.symm (φ (eA (WeakDual.toStrongDual x))))

/-- There is a counterexample to the statement that every `C⋆`-algebra morphism between two von
Neumann algebras is a `W⋆`-homomorphism. -/
theorem main :
    ¬ ∀ (A B A_pre B_pre : Type)
      [CStarAlgebra A] [CStarAlgebra B]
      [NormedAddCommGroup A_pre] [NormedSpace ℂ A_pre] [CompleteSpace A_pre]
      [NormedAddCommGroup B_pre] [NormedSpace ℂ B_pre] [CompleteSpace B_pre]
      (eA : StrongDual ℂ A_pre ≃ₗᵢ[ℂ] A) (eB : StrongDual ℂ B_pre ≃ₗᵢ[ℂ] B)
      (φ : A →⋆ₐ[ℂ] B),
      IsWStarHom eA eB φ := by
  sorry

end OMA.S_mo_76009
