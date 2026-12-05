import Mathlib

/-!
# Invariant bilinear form of an irreducible representation of a Hopf algebra

Source: https://mathoverflow.net/questions/484956

Question (MathOverflow 484956). Given a Hopf algebra `H` and an irreducible representation `π` on a
possibly infinite-dimensional vector space `V`, suppose `Ψ` is an `H`-invariant bilinear form on
`V ⊗ V` satisfying
  `Ψ ((π ⊗ π) (Δ ξ) (f₁ ⊗ f₂)) = ε(ξ) * Ψ (f₁ ⊗ f₂)`
for all `ξ ∈ H` and `f₁, f₂ ∈ V`, where `Δ` is the comultiplication and `ε` is the counit of `H`.
Is the invariant bilinear form on `V ⊗ V` unique up to scalar multiple?

Answer: No (even over `ℂ`). `main` states the negation of uniqueness over `ℂ`, using Mathlib's
`HopfAlgebra ℂ H`, `Coalgebra.comul`, and `Coalgebra.counit`.
-/

namespace OMA.S_mo_484956

open TensorProduct Coalgebra

/-- The tensor-product action `(π ⊗ π) : H ⊗[ℂ] H →ₗ[ℂ] Module.End ℂ (V ⊗[ℂ] V)` induced by a
representation `π : H →ₐ[ℂ] Module.End ℂ V`. -/
noncomputable def actTensor {H V : Type} [Ring H] [Algebra ℂ H]
    [AddCommGroup V] [Module ℂ V] (π : H →ₐ[ℂ] Module.End ℂ V) :
    H ⊗[ℂ] H →ₗ[ℂ] Module.End ℂ (V ⊗[ℂ] V) :=
  TensorProduct.lift
    { toFun := fun ξ₁ =>
        { toFun := fun ξ₂ => TensorProduct.map (π ξ₁) (π ξ₂)
          map_add' := fun ξ₂ ξ₂' => by
            ext v₁ v₂
            simp [map_add, TensorProduct.tmul_add]
          map_smul' := fun c ξ₂ => by
            ext v₁ v₂
            simp [map_smul, TensorProduct.tmul_smul] }
      map_add' := fun ξ₁ ξ₁' => by
        ext ξ₂ v₁ v₂
        simp [map_add, TensorProduct.add_tmul]
      map_smul' := fun c ξ₁ => by
        ext ξ₂ v₁ v₂
        simp [map_smul, TensorProduct.smul_tmul'] }

/-- A representation `π : H →ₐ[ℂ] Module.End ℂ V` is irreducible if `V` is nontrivial and the only
`H`-invariant `ℂ`-subspaces of `V` are `⊥` and `⊤`. -/
def IsIrreducibleRep {H V : Type} [Ring H] [Algebra ℂ H]
    [AddCommGroup V] [Module ℂ V] (π : H →ₐ[ℂ] Module.End ℂ V) : Prop :=
  Nontrivial V ∧
  ∀ W : Submodule ℂ V, (∀ (ξ : H) (v : V), v ∈ W → π ξ v ∈ W) → W = ⊥ ∨ W = ⊤

/-- `H`-invariance of a bilinear form `Ψ : V ⊗[ℂ] V →ₗ[ℂ] ℂ`:
`Ψ ((π ⊗ π)(Δ ξ)(f₁ ⊗ f₂)) = ε(ξ) * Ψ (f₁ ⊗ f₂)` for all `ξ ∈ H` and `f₁, f₂ ∈ V`. -/
def IsHopfInvariant {H V : Type} [Ring H] [HopfAlgebra ℂ H]
    [AddCommGroup V] [Module ℂ V]
    (π : H →ₐ[ℂ] Module.End ℂ V) (Ψ : V ⊗[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  ∀ (ξ : H) (f₁ f₂ : V),
    Ψ (actTensor π (Coalgebra.comul (R := ℂ) ξ) (f₁ ⊗ₜ[ℂ] f₂)) =
      Coalgebra.counit (R := ℂ) ξ * Ψ (f₁ ⊗ₜ[ℂ] f₂)

/-- An `H`-invariant bilinear form on an irreducible (possibly infinite-dimensional) representation
of a Hopf algebra `H` over `ℂ` need not be unique up to scalar multiple. -/
theorem main :
    ¬ (∀ (H V : Type) [Ring H] [HopfAlgebra ℂ H]
        [AddCommGroup V] [Module ℂ V]
        (π : H →ₐ[ℂ] Module.End ℂ V),
        IsIrreducibleRep π →
        ∀ (Ψ₁ Ψ₂ : V ⊗[ℂ] V →ₗ[ℂ] ℂ),
          IsHopfInvariant π Ψ₁ → IsHopfInvariant π Ψ₂ →
          Ψ₁ ≠ 0 → ∃ c : ℂ, Ψ₂ = c • Ψ₁) := by
  sorry

end OMA.S_mo_484956
