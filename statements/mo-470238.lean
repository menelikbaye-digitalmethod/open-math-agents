import Mathlib

/-!
# Cantor-Bernstein theorem for permutations (MathOverflow 470238)

For permutations `σ, τ : Equiv.Perm X`, say `σ` embeds into `τ` if there exists
an injective map `π : X → X` satisfying `π ∘ σ = τ ∘ π`. If `σ` embeds into `τ`
and `τ` embeds into `σ`, then `σ` and `τ` are conjugate in `Equiv.Perm X`.
-/

namespace OMA.S_mo_470238

/-- An embedding of permutation `σ` into permutation `τ` is an injective
equivariant map `π : X → X`. -/
def PermEmbed {X : Type*} (σ τ : Equiv.Perm X) : Prop :=
  ∃ π : X → X, Function.Injective π ∧ π ∘ σ = τ ∘ π

theorem main :
    ∀ (X : Type*) (σ τ : Equiv.Perm X),
      PermEmbed σ τ → PermEmbed τ σ → ∃ h : Equiv.Perm X, h * σ * h⁻¹ = τ := by
  sorry

end OMA.S_mo_470238
