import Mathlib

/-! # Correct definition of locally algebraic parabolic induction of a locally algebraic character
Source: https://mathoverflow.net/questions/145023

Unnormalized, left B-equivariance / right translation convention. The data used from the split group are its topological group of points G, B, the torus quotient q : B → T, and the subalgebra A of restrictions of regular functions in E[G_E]. The latter is stable under right translations. The characters are input after restriction to points, so the construction works more generally than for smooth χ and highest-weight ψ. No support condition is imposed (the flag variety is compact on points in the question).
-/
namespace OMA.S_mo_145023

open Filter Topology

variable {G E T : Type*} [Group G] [TopologicalSpace G] [Field E] [CommGroup T]

/-- Image of pointwise multiplication from algebraic functions tensor smooth functions, written as the span of products (images of pure tensors). -/
def algSmooth (A : Subalgebra E (G → E)) : Submodule E (G → E) :=
  Submodule.span E {f | ∃ a ∈ A, ∃ s : G → E, IsLocallyConstant s ∧ f = a * s}

/-- The usual unnormalized covariance condition for a character inflated to B. -/
def cov (B : Subgroup G) (η : B →* Eˣ) : Submodule E (G → E) where
  carrier := {f | ∀ (b : B) (x : G), f (b.val * x) = (η b : E) * f x}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg b x; change f _ + g _ = _ * (f _ + g _); rw [hf b x, hg b x, mul_add]
  smul_mem' := by intro c f hf b x; change c * f _ = _ * (c * f _); rw [hf b x]; ring

/-- Locally algebraic induction, as an equivariant function space. -/
def indLalg (A : Subalgebra E (G → E)) (B : Subgroup G) (q : B →* T) (χ ψ : T →* Eˣ) :=
  algSmooth A ⊓ cov B ((χ * ψ).comp q)

/-- The function-space definition affords the right-translation representation; its members are locally restrictions of regular functions, and multiplication of smooth and regular induced functions takes values in it. -/
theorem main : ∀ [IsTopologicalGroup G] (A : Subalgebra E (G → E))
    (hA : ∀ (a : G → E), a ∈ A → ∀ g : G, (fun x => a (x * g)) ∈ A)
    (B : Subgroup G) (q : B →* T) (χ ψ : T →* Eˣ),
    (∃ ρ : Representation E G (indLalg A B q χ ψ), ∀ g f x, (ρ g f).val x = f.val (x * g)) ∧
    (∀ f ∈ indLalg A B q χ ψ, ∀ x : G, ∃ a ∈ A, f =ᶠ[𝓝 x] a) ∧
    (∀ s ∈ cov B (χ.comp q), IsLocallyConstant s → ∀ a ∈ cov B (ψ.comp q), a ∈ A → a * s ∈ indLalg A B q χ ψ) := by sorry

end OMA.S_mo_145023
